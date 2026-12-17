#!/usr/bin/env bash
# Gate the public-entry observation stream and run its mutating controls.
#
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-none
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-word <case>
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-count <case>
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-tokens <case>
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-status <case>
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-error <case>
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-limits <case>
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-coverage <case>
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-outcome <case>
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-name <case>
#   bash Zigolean/ReleaseFast/Differential/public-compare.sh --control-class <case>
#
# The comparator reads the observation stream and the two tables; it does not
# trust the stream's `class` or `first_diff` fields.  It recomputes every
# relation the runner observed (reference and public outcomes, the exact error,
# the token lists, the independently packed words, the record count and the
# buffer extent) and requires the row's declared coverage, outcome, limits and
# fixture identity to be the table's.  A control first requires the unperturbed
# stream to pass, mutates exactly one field, requires the mutation to change the
# stream, and requires the comparison to reject it for that field.  A mutation
# the comparator does not reject prints `control-undetected` and exits 2.
set -euo pipefail

cd "$(dirname "$0")/../../.."
root=$(pwd)

d=Zigolean/ReleaseFast/Differential
out=${PUBLIC_RUN_OUT:-/tmp/releasefast-public-out}
obs=${PUBLIC_OBS:-$out/public.obs}
table=${PUBLIC_TABLE:-$d/public-cases.tsv}
cases=${PUBLIC_CASES:-$d/cases.tsv}

die_setup() { printf 'public-compare: %s\n' "$*" >&2; exit 2; }

# --- arguments ---------------------------------------------------------------
control=
control_case=
while [ "$#" -gt 0 ]; do
  case $1 in
    --control-none)
      [ -z "$control" ] || die_setup "unknown or incomplete control"
      control=none
      shift
      ;;
    --control-word|--control-count|--control-tokens|--control-status|--control-error|--control-limits|--control-coverage|--control-outcome|--control-name|--control-class)
      [ -z "$control" ] && [ "$#" -ge 2 ] || die_setup "unknown or incomplete control"
      control=$1
      control_case=$2
      shift 2
      ;;
    *) die_setup "unknown or incomplete control" ;;
  esac
done

[ -f "$table" ] || die_setup "missing $table"
[ -f "$cases" ] || die_setup "missing $cases"
[ -f "$obs" ] || die_setup "missing $obs"

# --- tables ------------------------------------------------------------------
declare -a t_name=() t_source=() t_cov=() t_out=() t_limits=()
declare -A s_path=() s_bytes=() s_sha=()
row=0
while IFS=$'\t' read -r name path cls depth bytes sha; do
  case $name in \#*|name|'') continue ;; esac
  [ -z "${s_path[$name]:-}" ] || die_setup "duplicate source case $name"
  s_path[$name]=$path
  s_bytes[$name]=$bytes
  s_sha[$name]=$sha
done < "$cases"

while IFS=$'\t' read -r name source cov outcome mi md mt; do
  case $name in \#*|name|'') continue ;; esac
  t_name[$row]=$name
  t_source[$row]=$source
  t_cov[$row]=$cov
  t_out[$row]=$outcome
  t_limits[$row]="$mi,$md,$mt"
  row=$((row + 1))
done < "$table"
rows=$row
[ "$rows" -gt 0 ] || die_setup "empty public case table"

for ((i = 0; i < rows; i++)); do
  src=${t_source[$i]}
  [ -n "${s_path[$src]:-}" ] || die_setup "public row ${t_name[$i]} names unknown source $src"
done

# --- table shape -------------------------------------------------------------
# A 45-row table that drops a corpus row and adds a fourth override is not the
# corpus this record claims.  Check membership and the three overrides here,
# before the observation stream is read.
declare -A public_name_seen=()
for ((i = 0; i < rows; i++)); do
  [ -z "${public_name_seen[${t_name[$i]}]:-}" ] ||
    die_setup "duplicate public row name ${t_name[$i]}"
  public_name_seen[${t_name[$i]}]=1
done

check_table_shape() {
  local i s name count override_count
  local limits mi rest mt bytes want_mt want_src
  local -A corpus_count=() override_seen=()

  for ((i = 0; i < rows; i++)); do
    name=${t_name[$i]}
    corpus_count[$name]=$(( ${corpus_count[$name]:-0} + 1 ))
    if [ "$name" != "${t_source[$i]}" ]; then
      override_seen[$name]=1
    fi
  done
  for s in "${!s_path[@]}"; do
    count=${corpus_count[$s]:-0}
    [ "$count" -eq 1 ] || { mismatch "$s" corpus-row || return 1; }
  done
  override_count=0
  for ((i = 0; i < rows; i++)); do
    [ "${t_name[$i]}" = "${t_source[$i]}" ] ||
      override_count=$((override_count + 1))
  done
  [ "$override_count" -eq 3 ] || { mismatch - override-count || return 1; }
  for s in limit-input-too-long fallback-capacity-refuse fallback-capacity-accept; do
    [ -n "${override_seen[$s]:-}" ] || { mismatch "$s" override-name || return 1; }
  done

  # The limits are the corpus row's own limits, or the named override's
  # deliberate relation to the fixture's byte length.  max_input and
  # max_tokens are both byte quantities; the delegation predicate is
  # max_tokens < n, not max_tokens < max_input.
  for ((i = 0; i < rows; i++)); do
    name=${t_name[$i]}
    limits=${t_limits[$i]}
    mi=${limits%%,*}
    rest=${limits#*,}
    mt=${rest##*,}
    bytes=${s_bytes[${t_source[$i]}]}
    if [ "$name" = "${t_source[$i]}" ]; then
      [ "$mi" -eq "$bytes" ] ||
        { mismatch "$name" ordinary-max-input || return 1; }
      want_mt=$bytes
      [ "$want_mt" -gt 0 ] || want_mt=1
      [ "$mt" -eq "$want_mt" ] ||
        { mismatch "$name" ordinary-max-tokens || return 1; }
    else
      case $name in
        fallback-capacity-refuse|fallback-capacity-accept)
          [ "$mt" -lt "$bytes" ] ||
            { mismatch "$name" fallback-delegation || return 1; }
          case $name in
            fallback-capacity-refuse) want_src=empty-object ;;
            *) want_src=whitespace ;;
          esac
          [ "${t_source[$i]}" = "$want_src" ] ||
            { mismatch "$name" override-source || return 1; }
          ;;
        limit-input-too-long)
          [ "${t_source[$i]}" = empty-object ] ||
            { mismatch "$name" override-source || return 1; }
          [ "$mi" -lt "$bytes" ] ||
            { mismatch "$name" limit-delegation || return 1; }
          ;;
        *)
          mismatch "$name" override-name || return 1
          ;;
      esac
    fi
  done
}

# --- the coverage file -------------------------------------------------------
# The run writes coverage.txt before the comparator runs; a checkout that only
# carries the tracked record uses expected-public/coverage.txt.  Absence of
# both is a failure.
coverage_file() {
  if [ -n "${PUBLIC_COVERAGE:-}" ]; then printf '%s' "$PUBLIC_COVERAGE"; return; fi
  if [ -f "$out/coverage.txt" ]; then printf '%s' "$out/coverage.txt"; return; fi
  if [ -f "$d/expected-public/coverage.txt" ]; then
    printf '%s' "$d/expected-public/coverage.txt"; return
  fi
  printf ''
}

check_coverage() {
  local f i key kind rowfield names expected_rows expected_names
  f=$(coverage_file)
  [ -n "$f" ] && [ -f "$f" ] || { mismatch - coverage-file || return 1; }

  local -A table_tags=() table_outs=() cov_tags=() cov_outs=()
  for ((i = 0; i < rows; i++)); do
    table_tags[${t_cov[$i]}]=1
    table_outs[${t_out[$i]}]=1
  done

  while read -r kind key rowfield names; do
    [ -z "$kind" ] && continue
    case $kind in
      tag)
        [ -n "${table_tags[$key]:-}" ] || { mismatch "$key" coverage-tag || return 1; }
        [ -z "${cov_tags[$key]:-}" ] || { mismatch "$key" coverage-tag || return 1; }
        cov_tags[$key]=1
        expected_rows=0
        expected_names=""
        for ((i = 0; i < rows; i++)); do
          if [ "${t_cov[$i]}" = "$key" ]; then
            expected_rows=$((expected_rows + 1))
            expected_names+="${t_name[$i]},"
          fi
        done
        expected_names=${expected_names%,}
        [ "${rowfield#rows=}" = "$expected_rows" ] ||
          { mismatch "$key" coverage-rows || return 1; }
        [ "${names#names=}" = "$expected_names" ] ||
          { mismatch "$key" coverage-names || return 1; }
        ;;
      outcome)
        [ -n "${table_outs[$key]:-}" ] || { mismatch "$key" coverage-outcome || return 1; }
        [ -z "${cov_outs[$key]:-}" ] || { mismatch "$key" coverage-outcome || return 1; }
        cov_outs[$key]=1
        expected_rows=0
        for ((i = 0; i < rows; i++)); do
          [ "${t_out[$i]}" = "$key" ] && expected_rows=$((expected_rows + 1))
        done
        [ "${rowfield#rows=}" = "$expected_rows" ] ||
          { mismatch "$key" coverage-outcome-rows || return 1; }
        ;;
      *)
        mismatch - coverage-shape || return 1
        ;;
    esac
  done < "$f"

  for key in "${!table_tags[@]}"; do
    [ -n "${cov_tags[$key]:-}" ] || { mismatch "$key" coverage-missing || return 1; }
  done
  for key in "${!table_outs[@]}"; do
    [ -n "${cov_outs[$key]:-}" ] || { mismatch "$key" coverage-outcome-missing || return 1; }
  done
}

# --- field helpers -----------------------------------------------------------
field_of() { # field -> name after '='; empty string if absent
  printf '%s' "${1#*=}"
}

words_count() {
  local w=$1
  if [ -z "$w" ]; then printf '0'; return; fi
  awk -F, '{ print NF }' <<< "$w"
}

tokens_count() {
  local t=$1
  if [ -z "$t" ]; then printf '0'; return; fi
  awk -F, '{ print NF }' <<< "$t"
}

is_status() {
  case $1 in ok|invalid|inputTooLong|depthExceeded|outOfCapacity) return 0 ;; esac
  return 1
}

FAIL_LINE=
mismatch() { FAIL_LINE="mismatch case=$1 field=$2"; return 1; }

# Parses one observation line into O_* globals.
parse_obs() {
  local line=$1
  IFS=$'\t' read -r -a p <<< "$line"
  [ "${#p[@]}" -eq 22 ] || return 1
  [ "${p[0]}" = case ] || return 1
  O_NAME=${p[1]}
  O_SOURCE=${p[2]#source=}
  O_COV=${p[3]#coverage=}
  O_OUT=${p[4]#outcome=}
  O_LIMITS=${p[5]#limits=}
  O_BYTES=${p[6]#bytes=}
  O_SHA=${p[7]#sha=}
  O_RS=${p[8]#ref.status=}
  O_RE=${p[9]#ref.error=}
  O_RC=${p[10]#ref.count=}
  O_RZ=${p[11]#ref.size=}
  O_RT=${p[12]#ref.tokens=}
  O_RW=${p[13]#ref.words=}
  O_NS=${p[14]#nat.status=}
  O_NE=${p[15]#nat.error=}
  O_NC=${p[16]#nat.count=}
  O_NZ=${p[17]#nat.size=}
  O_NT=${p[18]#nat.tokens=}
  O_NW=${p[19]#nat.words=}
  O_CLASS=${p[20]#class=}
  O_DIFF=${p[21]#first_diff=}
  [[ ${p[2]} == source=* && ${p[3]} == coverage=* && ${p[4]} == outcome=* &&
     ${p[5]} == limits=* && ${p[6]} == bytes=* && ${p[7]} == sha=* &&
     ${p[8]} == ref.status=* && ${p[9]} == ref.error=* &&
     ${p[10]} == ref.count=* && ${p[11]} == ref.size=* &&
     ${p[12]} == ref.tokens=* && ${p[13]} == ref.words=* &&
     ${p[14]} == nat.status=* && ${p[15]} == nat.error=* &&
     ${p[16]} == nat.count=* && ${p[17]} == nat.size=* &&
     ${p[18]} == nat.tokens=* && ${p[19]} == nat.words=* &&
     ${p[20]} == class=* && ${p[21]} == first_diff=* ]] || return 1
  is_status "$O_RS" || return 1
  is_status "$O_NS" || return 1
  [[ $O_RC =~ ^[0-9]+$ && $O_NC =~ ^[0-9]+$ && $O_RZ =~ ^[0-9]+$ &&
     $O_NZ =~ ^[0-9]+$ && $O_BYTES =~ ^[0-9]+$ ]] || return 1
  [ -z "$O_RW" ] || [[ $O_RW =~ ^[0-9a-f]{16}(,[0-9a-f]{16})*$ ]] || return 1
  [ -z "$O_NW" ] || [[ $O_NW =~ ^[0-9a-f]{16}(,[0-9a-f]{16})*$ ]] || return 1
  case $O_CLASS in agree|diverge) ;; *) return 1 ;; esac
  return 0
}

compare_streams() {
  local file=$1
  local -a lines=()
  local i name src cov outcome limits line
  local -A tag_seen=() out_seen=() name_seen=()
  local tag

  FAIL_LINE=
  check_table_shape || return 1
  check_coverage || return 1
  mapfile -t lines < "$file" || return 1
  [ "${#lines[@]}" -eq "$rows" ] || { mismatch - shape || return 1; }

  for ((i = 0; i < rows; i++)); do
    name=${t_name[$i]}
    src=${t_source[$i]}
    cov=${t_cov[$i]}
    outcome=${t_out[$i]}
    limits=${t_limits[$i]}
    line=${lines[$i]}

    parse_obs "$line" || { mismatch "$name" shape || return 1; }
    [ "$O_NAME" = "$name" ] || { mismatch "$name" name || return 1; }
    [ -z "${name_seen[$name]:-}" ] || { mismatch "$name" shape || return 1; }
    name_seen[$name]=1

    [ "$O_SOURCE" = "$src" ] || { mismatch "$name" source || return 1; }
    [ "$O_COV" = "$cov" ] || { mismatch "$name" coverage || return 1; }
    [ "$O_OUT" = "$outcome" ] || { mismatch "$name" outcome || return 1; }
    [ "$O_RS" = "$outcome" ] || { mismatch "$name" outcome || return 1; }
    [ "$O_LIMITS" = "$limits" ] || { mismatch "$name" limits || return 1; }
    [ "$O_BYTES" = "${s_bytes[$src]}" ] || { mismatch "$name" bytes || return 1; }
    [ "$O_SHA" = "${s_sha[$src]}" ] || { mismatch "$name" sha || return 1; }

    [ "$O_RS" = "$O_NS" ] || { mismatch "$name" nat.status || return 1; }
    [ "$O_RE" = "$O_NE" ] || { mismatch "$name" nat.error || return 1; }
    [ "$O_RC" = "$O_NC" ] || { mismatch "$name" nat.count || return 1; }
    [ "$O_RT" = "$O_NT" ] || { mismatch "$name" nat.tokens || return 1; }
    [ "$O_RW" = "$O_NW" ] || { mismatch "$name" nat.words || return 1; }

    [ "$O_RC" = "$(tokens_count "$O_RT")" ] || { mismatch "$name" ref.count || return 1; }
    [ "$O_NC" = "$(tokens_count "$O_NT")" ] || { mismatch "$name" nat.count || return 1; }
    [ "$O_RC" = "$(words_count "$O_RW")" ] || { mismatch "$name" ref.words || return 1; }
    [ "$O_NC" = "$(words_count "$O_NW")" ] || { mismatch "$name" nat.words || return 1; }

    if [ "$O_RS" = ok ]; then
      [ "$O_RE" = none ] || { mismatch "$name" ref.error || return 1; }
      [ "$O_NE" = none ] || { mismatch "$name" nat.error || return 1; }
      [ "$O_NZ" = "$((16 + 8 * O_NC))" ] || { mismatch "$name" nat.size || return 1; }
      [ "$O_RZ" = "$((16 + 8 * O_RC))" ] || { mismatch "$name" ref.size || return 1; }
    else
      [ "$O_RZ" = 0 ] || { mismatch "$name" ref.size || return 1; }
      [ "$O_NZ" = 0 ] || { mismatch "$name" nat.size || return 1; }
      [ "$O_RC" = 0 ] || { mismatch "$name" ref.count || return 1; }
      [ "$O_NC" = 0 ] || { mismatch "$name" nat.count || return 1; }
      [ -z "$O_RT" ] || { mismatch "$name" ref.tokens || return 1; }
      [ -z "$O_NT" ] || { mismatch "$name" nat.tokens || return 1; }
      [ "$O_RE" != none ] || { mismatch "$name" ref.error || return 1; }
      [ "$O_NE" != none ] || { mismatch "$name" nat.error || return 1; }
    fi

    [ "$O_CLASS" = agree ] || { mismatch "$name" class || return 1; }
    [ "$O_DIFF" = none ] || { mismatch "$name" class || return 1; }

    tag_seen[$cov]=$(( ${tag_seen[$cov]:-0} + 1 ))
    out_seen[$outcome]=$(( ${out_seen[$outcome]:-0} + 1 ))
  done

  for tag in plain policy staging depth limit fallback; do
    [ "${tag_seen[$tag]:-0}" -gt 0 ] || { mismatch - coverage || return 1; }
  done
  for out in ok invalid inputTooLong depthExceeded outOfCapacity; do
    [ "${out_seen[$out]:-0}" -gt 0 ] || { mismatch - outcome || return 1; }
  done

  for tag in policy staging depth limit fallback plain; do
    printf 'coverage tag %s rows=%s\n' "$tag" "${tag_seen[$tag]:-0}"
  done
  for out in ok invalid inputTooLong depthExceeded outOfCapacity; do
    printf 'coverage outcome %s rows=%s\n' "$out" "${out_seen[$out]:-0}"
  done
  printf 'compare: %s rows agree, 0 divergences\n' "$rows"
  return 0
}

if [ -z "$control" ] || [ "$control" = none ]; then
  compare_streams "$obs" || { printf '%s\n' "$FAIL_LINE"; exit 1; }
  exit 0
fi

# ------------------------------------------------------------------ controls
tmp=$(mktemp -d "${TMPDIR:-/tmp}/public-compare.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

if ! compare_streams "$obs" > "$tmp/baseline.txt"; then
  printf '%s\n' "$FAIL_LINE"
  exit 1
fi

mutate_field() { # infile outfile kind want
  local infile=$1 outfile=$2 kind=$3 want=$4
  local found=0 line name
  : > "$outfile"
  while IFS= read -r line || [ -n "$line" ]; do
    [ -z "$line" ] && continue
    IFS=$'\t' read -r -a p <<< "$line"
    name=${p[1]:-}
    if [ "$name" = "$want" ]; then
      found=1
      case $kind in
        word)
          local w=${p[19]#nat.words=} first tail last newlast newfirst
          [ -n "$w" ] || die_setup "control-word case $want has no words"
          first=${w%%,*}
          tail=${w#"$first"}
          last=${first: -1}
          newlast=$(printf '%x' $(( (16#$last + 1) % 16 )))
          newfirst="${first:0:${#first}-1}$newlast"
          p[19]="nat.words=$newfirst$tail"
          ;;
        count)
          p[16]="nat.count=$(( ${p[16]#nat.count=} + 1 ))"
          ;;
        tokens)
          local t=${p[18]#nat.tokens=} head rest
          [ -n "$t" ] || die_setup "control-tokens case $want has no tokens"
          head=${t%%,*}
          rest=${t#"$head"}
          p[18]="nat.tokens=punct.colon:0:1$rest"
          ;;
        status)
          p[14]="nat.status=invalid"
          ;;
        error)
          p[15]="nat.error=invalid:badEscape:1"
          ;;
        limits)
          local l=${p[5]#limits=}
          p[5]="limits=${l%,*},999"
          ;;
        coverage)
          local c=${p[3]#coverage=}
          if [ "$c" = plain ]; then p[3]="coverage=policy"; else p[3]="coverage=plain"; fi
          ;;
        outcome)
          p[4]="outcome=outOfCapacity"
          ;;
        name)
          p[1]="perturbed-$want"
          ;;
        class)
          p[20]="class=diverge"
          ;;
        *) die_setup "unknown mutation $kind" ;;
      esac
    fi
    local joined="${p[0]}"
    for ((j = 1; j < ${#p[@]}; j++)); do joined+=$'\t'"${p[$j]}"; done
    printf '%s\n' "$joined" >> "$outfile"
  done < "$infile"
  [ "$found" -eq 1 ] || die_setup "control case $want not found"
}

mutated=$tmp/public.obs
field=
case $control in
  --control-word) field=nat.words; mutate_field "$obs" "$mutated" word "$control_case" ;;
  --control-count) field=nat.count; mutate_field "$obs" "$mutated" count "$control_case" ;;
  --control-tokens) field=nat.tokens; mutate_field "$obs" "$mutated" tokens "$control_case" ;;
  --control-status) field=nat.status; mutate_field "$obs" "$mutated" status "$control_case" ;;
  --control-error) field=nat.error; mutate_field "$obs" "$mutated" error "$control_case" ;;
  --control-limits) field=limits; mutate_field "$obs" "$mutated" limits "$control_case" ;;
  --control-coverage) field=coverage; mutate_field "$obs" "$mutated" coverage "$control_case" ;;
  --control-outcome) field=outcome; mutate_field "$obs" "$mutated" outcome "$control_case" ;;
  --control-name) field=name; mutate_field "$obs" "$mutated" name "$control_case" ;;
  --control-class) field=class; mutate_field "$obs" "$mutated" class "$control_case" ;;
  *) die_setup "unknown control" ;;
esac

if cmp -s "$obs" "$mutated"; then
  printf 'control-undetected case=%s field=%s\n' "$control_case" "$field"
  exit 2
fi

set +e
compare_streams "$mutated" > "$tmp/control.out" 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ]; then
  printf 'control-undetected case=%s field=%s\n' "$control_case" "$field"
  exit 2
fi
if [ "$FAIL_LINE" != "mismatch case=$control_case field=$field" ]; then
  printf 'control-undetected case=%s field=%s\n' "$control_case" "$field"
  exit 2
fi
printf '%s\n' "$FAIL_LINE"
exit 1
