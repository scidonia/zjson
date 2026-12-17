#!/usr/bin/env bash
# The tracked public-entry observation stream agrees with the reference parser
# row for row over the tracked corpus, and the comparator rejects every
# perturbation of it.
#
#   bash Zigolean/ReleaseFast/Differential/contracts/public-differential.sh
#
# The scenario reads the tracked record and the two tables; it neither rebuilds
# nor re-runs the executable, and it writes only to a temporary directory.  The
# comparator's mutations are made on temporary copies of the record.
set -euo pipefail
export LC_ALL=C

cd "$(dirname "$0")/../../../.."
d=Zigolean/ReleaseFast/Differential
exp=$d/expected-public
obs=$exp/public.obs
table=$d/public-cases.tsv
cases=$d/cases.tsv
tmp=$(mktemp -d "${TMPDIR:-/tmp}/public-differential.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fail() { printf 'public-differential: %s\n' "$*" >&2; exit 1; }

[ -f "$obs" ] || fail "missing expected-public/public.obs"

# --- shape and table order ---------------------------------------------------
table_rows=$(awk -F'\t' '$1 == "name" || $1 ~ /^#/ || NF == 0 { next } { n++ } END { print n + 0 }' "$table")
[ "$table_rows" -eq 45 ] || fail "public-cases.tsv has $table_rows data rows, want 45"
obs_rows=$(wc -l < "$obs")
[ "$obs_rows" -eq 45 ] || fail "public.obs has $obs_rows rows, want 45"

bad=$(awk -F'\t' '$1 != "case" || NF != 22 { print NR }' "$obs")
[ -z "$bad" ] || fail "public.obs has a malformed row at line $bad"

awk -F'\t' '!($1 == "name" || $1 ~ /^#/ || NF == 0) { print $1 }' "$table" > "$tmp/table.names"
awk -F'\t' '{ print $2 }' "$obs" > "$tmp/obs.names"
if ! diff -u "$tmp/table.names" "$tmp/obs.names" > "$tmp/names.diff"; then
  cat "$tmp/names.diff" >&2
  fail "public.obs rows are not in public-cases.tsv order"
fi

# --- agreement and record relations -----------------------------------------
bad=$(awk -F'\t' '$21 != "class=agree" { print $2 ": " $21 }' "$obs")
[ -z "$bad" ] || fail "row $bad"
bad=$(awk -F'\t' '$22 != "first_diff=none" { print $2 ": " $22 }' "$obs")
[ -z "$bad" ] || fail "row $bad"

set +e
violations=$(awk -F'\t' '
  FNR == NR {
    if ($1 == "name" || $1 ~ /^#/ || NF == 0) next
    bytes[$1] = $5; sha[$1] = $6; next
  }
  {
    n = $2
    src = $3; sub(/^source=/, "", src)
    if ($7 != "bytes=" bytes[src]) { print n " bytes=" $7 " want " bytes[src]; bad = 1 }
    if ($8 != "sha=" sha[src]) { print n " sha=" $8; bad = 1 }
    if (substr($10, 11) != substr($16, 11)) { print n " ref.error != nat.error"; bad = 1 }
    if (substr($11, 11) != substr($17, 11)) { print n " ref.count != nat.count"; bad = 1 }
    if (substr($13, 12) != substr($19, 12)) { print n " ref.tokens != nat.tokens"; bad = 1 }
    if (substr($14, 11) != substr($20, 11)) { print n " ref.words != nat.words"; bad = 1 }
    if ($9 == "ref.status=ok") {
      rc = substr($11, 11); rz = substr($12, 10)
      nc = substr($17, 11); nz = substr($18, 10)
      if (nz != 16 + 8 * nc) { print n " nat.size != 16+8*nat.count"; bad = 1 }
      if (rz != 16 + 8 * rc) { print n " ref.size != 16+8*ref.count"; bad = 1 }
    }
  }
  END { exit bad }
' "$cases" "$obs")
rc=$?
set -e
[ "$rc" -eq 0 ] || fail "record relations violated: $violations"

# --- staging rows are ordinary entry refusals -------------------------------
stage_count=$(awk -F'\t' '$4 == "coverage=staging" { n++ } END { print n + 0 }' "$obs")
[ "$stage_count" -eq 4 ] || fail "public.obs has $stage_count staging rows, want 4"
bad=$(awk -F'\t' '$4 == "coverage=staging" &&
  ($5 != "outcome=invalid" || $9 != "ref.status=invalid" ||
   $15 != "nat.status=invalid" || $10 == "ref.error=none" ||
   substr($10, 11) != substr($16, 11)) { print $2 }' "$obs")
[ -z "$bad" ] || fail "staging row $bad is not an exact invalid refusal"
if grep -q 'stage-only' "$obs"; then
  fail "public.obs carries a stage-only value"
fi

# --- coverage ----------------------------------------------------------------
tag_count() { awk -F'\t' -v k="$1" '$4 == "coverage=" k { n++ } END { print n + 0 }' "$obs"; }
outcome_count() { awk -F'\t' -v k="$1" '$5 == "outcome=" k { n++ } END { print n + 0 }' "$obs"; }

for pair in plain:21 policy:13 staging:4 depth:4 limit:1 fallback:2; do
  tag=${pair%:*}; want=${pair#*:}
  got=$(tag_count "$tag")
  [ "$got" -eq "$want" ] || fail "coverage tag $tag has $got rows, want $want"
done
for pair in ok:17 invalid:24 inputTooLong:1 depthExceeded:2 outOfCapacity:1; do
  out=${pair%:*}; want=${pair#*:}
  got=$(outcome_count "$out")
  [ "$got" -eq "$want" ] || fail "outcome $out has $got rows, want $want"
done

[ -f "$exp/coverage.txt" ] || fail "missing expected-public/coverage.txt"
while read -r kind key rows names; do
  if [ -z "$kind" ]; then continue; fi
  n=${rows#rows=}
  case $kind in
    tag) want=$(tag_count "$key") ;;
    outcome) want=$(outcome_count "$key") ;;
    *) fail "coverage.txt has an unknown line kind '$kind'" ;;
  esac
  [ "$n" = "$want" ] || fail "coverage.txt $kind $key records $n rows, observed $want"
  if [ "$kind" = tag ]; then
    list=${names#names=}
    [ -n "$list" ] || fail "coverage.txt tag $key records no names"
    c=$(printf '%s' "$list" | awk -F, '{ print NF }')
    [ "$c" = "$n" ] || fail "coverage.txt tag $key names $c, rows $n"
  fi
done < "$exp/coverage.txt"

# --- recorded hashes ---------------------------------------------------------
[ -f "$exp/observations.sha256" ] || fail "missing expected-public/observations.sha256"
awk 'NF == 2 { print $2 }' "$exp/observations.sha256" | sort > "$tmp/sha.names"
printf '%s\n' public.obs metadata.txt controls.txt coverage.txt | sort > "$tmp/sha.want"
if ! diff -u "$tmp/sha.want" "$tmp/sha.names" > "$tmp/sha.diff"; then
  cat "$tmp/sha.diff" >&2
  fail "observations.sha256 does not cover exactly the four record files"
fi
( cd "$exp" && sha256sum -c observations.sha256 >/dev/null ) ||
  fail "observations.sha256 does not verify the tracked record"

# --- comparator --------------------------------------------------------------
if ! PUBLIC_OBS=$obs bash "$d/public-compare.sh" > "$tmp/compare.txt" 2>&1; then
  cat "$tmp/compare.txt" >&2
  fail "public-compare rejected expected-public/public.obs"
fi
for line in \
    'coverage tag plain rows=21' \
    'coverage tag policy rows=13' \
    'coverage tag staging rows=4' \
    'coverage tag depth rows=4' \
    'coverage tag limit rows=1' \
    'coverage tag fallback rows=2' \
    'coverage outcome ok rows=17' \
    'coverage outcome invalid rows=24' \
    'coverage outcome inputTooLong rows=1' \
    'coverage outcome depthExceeded rows=2' \
    'coverage outcome outOfCapacity rows=1' \
    'compare: 45 rows agree, 0 divergences'; do
  grep -qxF "$line" "$tmp/compare.txt" || fail "public-compare did not report '$line'"
done

if ! PUBLIC_OBS=$obs bash "$d/public-compare.sh" --control-none > "$tmp/none.txt" 2>&1; then
  cat "$tmp/none.txt" >&2
  fail "the no-op control did not pass"
fi

check_control() { # flag field
  local flag=$1 field=$2 out rc
  set +e
  out=$(PUBLIC_OBS=$obs bash "$d/public-compare.sh" "$flag" empty-object 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "$flag exited $rc, want 1: $out"
  [ "$out" = "mismatch case=empty-object field=$field" ] ||
    fail "$flag printed '$out', want 'mismatch case=empty-object field=$field'"
}

check_control --control-word nat.words
check_control --control-count nat.count
check_control --control-tokens nat.tokens
check_control --control-status nat.status
check_control --control-error nat.error
check_control --control-limits limits
check_control --control-coverage coverage
check_control --control-outcome outcome
check_control --control-name name
check_control --control-class class

printf 'public-differential: ok rows=45 agree=45 divergences=0 controls=10\n'
