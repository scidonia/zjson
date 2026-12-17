#!/usr/bin/env bash
# Run the public-entry differential, the synthetic producer control, the
# comparator and its mutating controls, and write the deterministic record.
#
#   bash Zigolean/ReleaseFast/Differential/public-run.sh
#   PUBLIC_PUBLISH=1 bash Zigolean/ReleaseFast/Differential/public-run.sh
#
# `public-build.sh` must have produced the executables and `metadata.txt` in the
# work directory.  The raw record is written to PUBLIC_RUN_OUT (default
# /tmp/releasefast-public-out); the tracked `expected-public/` files are written
# only when PUBLIC_PUBLISH=1, and only after the comparator has accepted the
# stream and every control has failed for its named field.
set -euo pipefail

cd "$(dirname "$0")/../../.."
root=$(pwd)

d=Zigolean/ReleaseFast/Differential
out=${PUBLIC_RUN_OUT:-/tmp/releasefast-public-out}
entry=.lake/build/bin/zigolean-releasefast-entry-check
control=.lake/build/bin/zigolean-releasefast-entry-producer-control
table=$d/public-cases.tsv
cases=$d/cases.tsv

die() { printf 'public-run: %s\n' "$*" >&2; exit 1; }

[ -x "$entry" ] || die "missing $entry; run public-build.sh"
[ -x "$control" ] || die "missing $control; run public-build.sh"
[ -f "$table" ] || die "missing $table"
[ -f "$cases" ] || die "missing $cases"
[ -f "$out/metadata.txt" ] || die "missing $out/metadata.txt; run public-build.sh"
mkdir -p "$out"

# --- corpus identity ---------------------------------------------------------
declare -A s_path=() s_bytes=() s_sha=()
while IFS=$'\t' read -r name path cls depth bytes sha; do
  case $name in \#*|name|'') continue ;; esac
  [ -z "${s_path[$name]:-}" ] || die "duplicate source case $name"
  s_path[$name]=$path
  s_bytes[$name]=$bytes
  s_sha[$name]=$sha
done < "$cases"

declare -A seen=()
public_rows=0
while IFS=$'\t' read -r name source cov outcome mi md mt; do
  case $name in \#*|name|'') continue ;; esac
  [ -z "${seen[$name]:-}" ] || die "duplicate public case $name"
  seen[$name]=1
  [ -n "${s_path[$source]:-}" ] || die "public case $name names unknown source $source"
  fixture=${s_path[$source]}
  [ -f "$fixture" ] || die "missing fixture $fixture for $source"
  got_bytes=$(wc -c < "$fixture")
  got_sha=$(sha256sum "$fixture" | cut -d' ' -f1)
  [ "$got_bytes" = "${s_bytes[$source]}" ] ||
    die "fixture length mismatch source=$source got=$got_bytes want=${s_bytes[$source]}"
  [ "$got_sha" = "${s_sha[$source]}" ] ||
    die "fixture sha256 mismatch source=$source"
  public_rows=$((public_rows + 1))
done < "$table"
printf 'public-run: corpus verified rows=%s\n' "$public_rows"

# --- the differential --------------------------------------------------------
PUBLIC_TABLE=$table PUBLIC_CASES=$cases "$entry" > "$out/public.obs"
printf 'public-run: observation stream rows=%s sha256=%s\n' \
  "$(wc -l < "$out/public.obs")" "$(sha256sum "$out/public.obs" | cut -d' ' -f1)"

# --- the synthetic producer control -----------------------------------------
"$control" > "$out/control.obs"
expected=$'control\tproducer-refusal\tsource=empty-object\tlimits=1048576,128,1048576\tref=ok\tstatus=invalid\terror=invalid:badLiteral:0:66616c7365\texpected=invalid:badLiteral:0:66616c7365\tclass=pass'
got=$(cat "$out/control.obs")
[ "$got" = "$expected" ] ||
  die "producer control printed '$got', want '$expected'"
printf 'public-run: producer control ok (fake header decoded as producerRefusal)\n'

# --- coverage ----------------------------------------------------------------
{
  awk -F'\t' 'BEGIN{OFS=" "}
    $1=="name" || $1 ~ /^#/ || NF==0 {next}
    {c[$3]=c[$3]+1; names[$3]=names[$3] "," $1}
    END {
      split("plain policy staging depth limit fallback", order, " ")
      for (i=1;i<=6;i++) {
        k=order[i]
        if (c[k] > 0) {
          n=names[k]; sub(/^,/, "", n)
          print "tag", k, "rows=" c[k], "names=" n
        }
      }
    }' "$table"
  awk -F'\t' '$1=="case" { v=$5; sub(/^outcome=/, "", v); o[v]++ }
    END {
      split("ok invalid inputTooLong depthExceeded outOfCapacity", order, " ")
      for (i=1;i<=5;i++) if (o[order[i]] > 0) print "outcome", order[i], "rows=" o[order[i]]
    }' "$out/public.obs"
} > "$out/coverage.txt"

# --- the comparator and its mutating controls --------------------------------
PUBLIC_RUN_OUT=$out PUBLIC_TABLE=$table PUBLIC_CASES=$cases \
  bash "$d/public-compare.sh" | tee "$out/compare.txt"

check_control() {
  local flag=$1 case_name=$2 field=$3 output rc
  set +e
  output=$(PUBLIC_RUN_OUT=$out PUBLIC_TABLE=$table PUBLIC_CASES=$cases \
    bash "$d/public-compare.sh" "$flag" "$case_name" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || die "control $flag exited $rc, want 1: $output"
  [ "$output" = "mismatch case=$case_name field=$field" ] ||
    die "control $flag printed '$output', want 'mismatch case=$case_name field=$field'"
  printf '%s: exit 1 field=%s\n' "$flag" "$field" >> "$out/controls-run.txt"
}

set +e
none_out=$(PUBLIC_RUN_OUT=$out PUBLIC_TABLE=$table PUBLIC_CASES=$cases \
  bash "$d/public-compare.sh" --control-none 2>&1)
none_rc=$?
set -e
[ "$none_rc" -eq 0 ] || die "control-none exited $none_rc: $none_out"
: > "$out/controls-run.txt"
printf 'control-none: ok\n' >> "$out/controls-run.txt"

check_control --control-word empty-object nat.words
check_control --control-count empty-object nat.count
check_control --control-tokens empty-object nat.tokens
check_control --control-status empty-object nat.status
check_control --control-error empty-object nat.error
check_control --control-limits empty-object limits
check_control --control-coverage empty-object coverage
check_control --control-outcome empty-object outcome
check_control --control-name empty-object name
check_control --control-class empty-object class

# --- the static control record ----------------------------------------------
release_empty=$(awk -F'\t' '$2 == "empty-object" { print; exit }' "$out/public.obs")
[ -n "$release_empty" ] || die "the release stream has no empty-object row"
{
  printf 'control\t%s\n' "$got"
  printf 'release-side\t%s\n' "$release_empty"
  grep '^linkselection.tape_abi_zig.relocations ' "$out/metadata.txt"
  grep '^linkselection.tape_flat_zig.relocations ' "$out/metadata.txt"
  grep '^linkselection.tape_abi_zig.undefined ' "$out/metadata.txt"
  grep '^linkselection.tape_flat_zig.undefined ' "$out/metadata.txt"
} > "$out/controls.txt"

# --- the record --------------------------------------------------------------
( cd "$out" && sha256sum public.obs metadata.txt controls.txt coverage.txt \
    > observations.sha256 )
printf 'public-run: controls 10/10 failed as required; no-op and producer control ok\n'
printf 'public-run: record at %s\n' "$out"

if [ "${PUBLIC_PUBLISH:-0}" = 1 ]; then
  mkdir -p "$d/expected-public"
  cp "$out/public.obs" "$out/metadata.txt" "$out/controls.txt" \
     "$out/coverage.txt" "$out/observations.sha256" "$d/expected-public/"
  printf 'public-run: published expected-public/\n'
fi
