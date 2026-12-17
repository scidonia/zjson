#!/usr/bin/env bash
# The three raw-noncharacter corpus rows are required agreements: the native
# public refusal, the native raw walk abort, and the model's raw abort and
# exposed public refusal all name a noncharacter at the same byte offset.
#
#   bash Zigolean/ReleaseFast/Differential/contracts/raw-noncharacter-agreement.sh
#
# The differential is run into a temporary work directory. The expected
# summary is counted from the tracked comparison table, so the contract follows
# the recorded corpus instead of a fixed case count.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
d=Zigolean/ReleaseFast/Differential
pins=$d/expected/comparisons.tsv
out=$(mktemp -d "${TMPDIR:-/tmp}/r6-raw-noncharacter.XXXXXX")
trap 'rm -rf "$out"' EXIT

fail() { printf 'raw-noncharacter-agreement: %s\n' "$*" >&2; exit 1; }

field_of() { # line key
  printf '%s\n' "$1" | tr '\t' '\n' | awk -F= -v k="$2" '$1 == k { print $2; exit }'
}

line_for() { # stream case
  awk -F'\t' -v n="$2" '$1 == "case" && $2 == n { print; exit }' "$1"
}

table_verdict() { # case
  awk -F'\t' -v n="$1" '$1 == n { print $2; exit }' "$pins"
}

expect_fields() { # label line key=value ...
  local label=$1 line=$2 kv k v got
  shift 2
  for kv in "$@"; do
    k=${kv%%=*}
    v=${kv#*=}
    got=$(field_of "$line" "$k")
    [ "$got" = "$v" ] || fail "$label $k is '$got', want '$v'"
  done
}

if ! R6_OUT=$out bash "$d/run.sh" > "$out/run.log" 2>&1; then
  cat "$out/run.log" >&2
  fail "the differential run did not complete"
fi

# Given: the run's summary is the one the tracked comparison table records.
agree=$(awk -F'\t' '!/^#/ && NF && $2 == "agree"' "$pins" | wc -l)
pinned=$(awk -F'\t' '!/^#/ && NF && $2 == "named-divergence"' "$pins" | wc -l)
staged=$(awk -F'\t' '!/^#/ && NF && $2 == "stage-only"' "$pins" | wc -l)
want="compare: $agree agree, $pinned divergences pinned, $staged stage-only"
got=$(grep '^compare:' "$out/compare.txt" | tail -n1)
[ "$got" = "$want" ] || fail "compare summary is '$got', want '$want'"

# Then: each row carries the same refusal on both halves of both streams.
check_case() { # name offset
  local name=$1 offset=$2 nline mline
  nline=$(line_for "$out/native.obs" "$name")
  [ -n "$nline" ] || fail "the native stream has no $name line"
  expect_fields "$name native" "$nline" \
    status=invalid reason=noncharacter offset="$offset" \
    count=0 words= \
    wresult=aborted wreason=sinkAbort woffset="$offset" wcount=0 \
    wrefuse="noncharacter,$offset" pfold=agree

  mline=$(line_for "$out/model.obs" "$name")
  [ -n "$mline" ] || fail "the model stream has no $name line"
  expect_fields "$name model" "$mline" \
    status=aborted reason=sinkAbort offset="$offset" \
    count=0 words= refusal="noncharacter,$offset" \
    pstatus=invalid preason=noncharacter poffset="$offset"
}

check_case raw-noncharacter-fffe 1
check_case raw-noncharacter-fdd0 1
check_case raw-noncharacter-key 2

for name in raw-noncharacter-fffe raw-noncharacter-fdd0 raw-noncharacter-key; do
  verdict=$(table_verdict "$name")
  [ "$verdict" = agree ] || fail "$name verdict is '$verdict', want 'agree'"
done

printf 'raw-noncharacter-agreement: ok %s\n' "$want"
