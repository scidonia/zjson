#!/usr/bin/env bash
# Compare the native and model observation streams against the case table and
# the pinned reason rows.
#
#   bash Zigolean/ParserProof/Consumer/compare.sh
#   bash Zigolean/ParserProof/Consumer/compare.sh --control-none
#   bash Zigolean/ParserProof/Consumer/compare.sh --control-word <case>
#   bash Zigolean/ParserProof/Consumer/compare.sh --control-count <case>
#   bash Zigolean/ParserProof/Consumer/compare.sh --control-offset <case>
#   bash Zigolean/ParserProof/Consumer/compare.sh --control-reason <case>
#   bash Zigolean/ParserProof/Consumer/compare.sh --control-status <case>
#
# A control first requires the unperturbed streams to agree, then mutates one
# field of one row in a temporary copy and requires the comparison to fail for
# that field. A mutation the comparison does not reject prints
# `control-undetected case=<case> field=<field>` and exits 2. The plain
# invocation runs no control. The streams default to
# $CONSUMER_OUT/{model,native}.obs and may be overridden with CONSUMER_MODEL and
# CONSUMER_NATIVE.
set -euo pipefail

cd "$(dirname "$0")/../../.."

consumer=Zigolean/ParserProof/Consumer
out=${CONSUMER_OUT:-/tmp/h4-consumer-out}
model=${CONSUMER_MODEL:-$out/model.obs}
native=${CONSUMER_NATIVE:-$out/native.obs}
table=${CONSUMER_CASES:-$consumer/cases.tsv}
reasons=$consumer/expected/reasons.tsv

usage() {
  printf 'compare: unknown or incomplete control\n' >&2
  exit 2
}

control=
control_case=
while [ "$#" -gt 0 ]; do
  case $1 in
    --control-none)
      [ -z "$control" ] || usage
      control=none
      shift
      ;;
    --control-word|--control-count|--control-offset|--control-reason|--control-status)
      [ -z "$control" ] && [ "$#" -ge 2 ] || usage
      control=$1
      control_case=$2
      shift 2
      ;;
    *)
      usage
      ;;
  esac
done

[ -f "$table" ] || { printf 'compare: missing %s\n' "$table" >&2; exit 2; }
[ -f "$reasons" ] || { printf 'compare: missing %s\n' "$reasons" >&2; exit 2; }

mapfile -t names < <(awk -F'\t' '!/^#/ && NF && $1 != "name" { print $1 }' "$table")
mapfile -t classes < <(awk -F'\t' '!/^#/ && NF && $1 != "name" { print $3 }' "$table")
rows=${#names[@]}
[ "$rows" -gt 0 ] || { printf 'compare: empty case table\n' >&2; exit 2; }

shared_reasons=' unexpectedEnd unexpectedByte badLiteral badNumber badEscape unpairedSurrogate noncharacter controlCharacter expectedColon expectedComma trailingData '

declare -a reason_cases=()
declare -A pinned_native=() pinned_model=() pinned_verdict=()
divergences=0
while IFS=$'\t' read -r c nr mr v extra; do
  [ -z "$c" ] && continue
  case $c in \#*) continue ;; esac
  if [ -n "${extra:-}" ] || [ -z "${v:-}" ]; then
    printf 'compare: malformed reason row for %s\n' "$c" >&2
    exit 2
  fi
  reason_cases+=("$c")
  pinned_native[$c]=$nr
  pinned_model[$c]=$mr
  pinned_verdict[$c]=$v
  [ "$v" = divergence ] && divergences=$((divergences + 1))
done < "$reasons"

FAIL_LINE=

mismatch() { FAIL_LINE="mismatch case=$1 field=$2"; return 1; }

# Parse one observation line into status,reason,offset,count,words. Returns 1
# on a malformed line. The line must be exactly seven tab-separated fields.
parse_obs() {
  local line=$1
  local f1 f2 f3 f4 f5 f6 f7 extra
  IFS=$'\t' read -r f1 f2 f3 f4 f5 f6 f7 extra <<< "$line"
  [ -n "${extra:-}" ] && return 1
  [[ $f3 =~ ^status=(ok|invalid|limit)$ ]] || return 1
  [[ $f4 =~ ^reason=([A-Za-z][A-Za-z]*)$ ]] || return 1
  [[ $f5 =~ ^offset=([0-9]+)$ ]] || return 1
  [[ $f6 =~ ^count=([0-9]+)$ ]] || return 1
  [[ $f7 == words=* ]] || return 1
  P_STATUS=${f3#status=}
  P_REASON=${f4#reason=}
  P_OFFSET=${f5#offset=}
  P_COUNT=${f6#count=}
  P_WORDS=${f7#words=}
  if [ -n "$P_WORDS" ]; then
    [[ $P_WORDS =~ ^[0-9a-f]{16}(,[0-9a-f]{16})*$ ]] || return 1
    P_WORDS_N=$(awk -F, '{print NF}' <<< "$P_WORDS")
  else
    P_WORDS_N=0
  fi
  return 0
}

compare_streams() {
  local mfile=$1 nfile=$2
  local -a mlines=() nlines=()
  local i name cls mline nline
  local ms mr mo mc mw ns nr no nc nw
  local buffer=

  FAIL_LINE=
  if ! mapfile -t mlines < "$mfile"; then
    mismatch - shape || return 1
  fi
  if ! mapfile -t nlines < "$nfile"; then
    mismatch - shape || return 1
  fi
  if [ "${#mlines[@]}" -ne "$rows" ] || [ "${#nlines[@]}" -ne "$rows" ]; then
    mismatch - shape || return 1
  fi

  declare -A seen=()
  for ((i = 0; i < rows; i++)); do
    name=${names[$i]}
    cls=${classes[$i]}
    mline=${mlines[$i]}
    nline=${nlines[$i]}

    parse_obs "$mline" || { mismatch "$name" shape || return 1; }
    ms=$P_STATUS; mr=$P_REASON; mo=$P_OFFSET; mc=$P_COUNT; mw=$P_WORDS
    local mwn=$P_WORDS_N
    parse_obs "$nline" || { mismatch "$name" shape || return 1; }
    ns=$P_STATUS; nr=$P_REASON; no=$P_OFFSET; nc=$P_COUNT; nw=$P_WORDS
    local nwn=$P_WORDS_N

    case $mline in "case"$'\t'"$name"$'\t'*) ;; *) mismatch "$name" shape || return 1 ;; esac
    case $nline in "case"$'\t'"$name"$'\t'*) ;; *) mismatch "$name" shape || return 1 ;; esac

    case $cls in
      accept)  [ "$ms" = ok ] && [ "$ns" = ok ] || { mismatch "$name" status || return 1; } ;;
      limit)   [ "$ms" = limit ] && [ "$ns" = limit ] || { mismatch "$name" status || return 1; } ;;
      reject)  [ "$ms" = invalid ] && [ "$ns" = invalid ] || { mismatch "$name" status || return 1; } ;;
      *) mismatch "$name" status || return 1 ;;
    esac

    if [ "$cls" = accept ]; then
      [ "$mr" = none ] && [ "$nr" = none ] || { mismatch "$name" reason || return 1; }
      [ "$mo" = 0 ] && [ "$no" = 0 ] || { mismatch "$name" offset || return 1; }
      [ "$mc" = "$mwn" ] && [ "$nc" = "$nwn" ] || { mismatch "$name" count || return 1; }
      [ "$mc" = "$nc" ] || { mismatch "$name" count || return 1; }
      [ "$mw" = "$nw" ] || { mismatch "$name" words || return 1; }
    elif [ "$cls" = limit ]; then
      [ "$mo" = "$no" ] || { mismatch "$name" offset || return 1; }
      if [ "${pinned_native[$name]:-}" != "$nr" ] ||
         [ "${pinned_model[$name]:-}" != "$mr" ] ||
         [ "${pinned_verdict[$name]:-}" != not-compared ]; then
        mismatch "$name" reason || return 1
      fi
      seen[$name]=1
    else
      [ "$mo" = "$no" ] || { mismatch "$name" offset || return 1; }
      if [ -z "${pinned_verdict[$name]:-}" ] ||
         [ "${pinned_native[$name]}" != "$nr" ] ||
         [ "${pinned_model[$name]}" != "$mr" ]; then
        mismatch "$name" reason || return 1
      fi
      local verdict=${pinned_verdict[$name]}
      local shared=1
      case $shared_reasons in *" $nr "*) ;; *) shared=0 ;; esac
      case $shared_reasons in *" $mr "*) ;; *) shared=0 ;; esac
      if [ "$verdict" = agree ]; then
        [ "$nr" = "$mr" ] && [ "$shared" -eq 1 ] || { mismatch "$name" reason || return 1; }
      elif [ "$verdict" = divergence ]; then
        [ "$shared" -eq 0 ] || { mismatch "$name" reason || return 1; }
      else
        mismatch "$name" reason || return 1
      fi
      seen[$name]=1
    fi

    buffer+="agree case=$name class=$cls"$'\n'
  done

  for name in "${reason_cases[@]}"; do
    [ -n "${seen[$name]:-}" ] || { mismatch "$name" reason || return 1; }
  done

  printf '%s' "$buffer"
  printf 'compare: %s rows agree, %s divergences pinned\n' "$rows" "$divergences"
  return 0
}

# --- controls ----------------------------------------------------------------
mutate_stream() {
  local infile=$1 outfile=$2 kind=$3 want=$4
  local found=0 line f1 f2 f3 f4 f5 f6 f7 extra
  local num first tailwords last newfirst newlast r
  : > "$outfile"
  while IFS= read -r line || [ -n "$line" ]; do
    [ -z "$line" ] && continue
    IFS=$'\t' read -r f1 f2 f3 f4 f5 f6 f7 extra <<< "$line"
    if [ "$f2" = "$want" ]; then
      found=1
      case $kind in
        word)
          [ "$f3" = status=ok ] || { printf 'compare: control-word needs an accept case\n' >&2; exit 2; }
          local words=${f7#words=}
          [ -n "$words" ] || { printf 'compare: control-word case has no words\n' >&2; exit 2; }
          first=${words%%,*}
          tailwords=${words#"$first"}
          last=${first: -1}
          newlast=$(printf '%x' $(( (16#$last + 1) % 16 )))
          newfirst="${first:0:${#first}-1}$newlast"
          f7="words=$newfirst$tailwords"
          ;;
        count)
          num=${f6#count=}
          f6="count=$((num + 1))"
          ;;
        offset)
          [ "$f3" = status=invalid ] || { printf 'compare: control-offset needs a reject case\n' >&2; exit 2; }
          num=${f5#offset=}
          f5="offset=$((num + 1))"
          ;;
        reason)
          [ "$f3" = status=invalid ] || { printf 'compare: control-reason needs a reject case\n' >&2; exit 2; }
          r=${f4#reason=}
          if [ "$r" = unexpectedByte ]; then r=badEscape; else r=unexpectedByte; fi
          f4="reason=$r"
          ;;
        status)
          [ "$f3" = status=ok ] || { printf 'compare: control-status needs an accept case\n' >&2; exit 2; }
          f3=status=invalid
          ;;
        *) exit 2 ;;
      esac
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
      "$f1" "$f2" "$f3" "$f4" "$f5" "$f6" "$f7" >> "$outfile"
  done < "$infile"
  [ "$found" -eq 1 ] || { printf 'compare: control case %s not found\n' "$want" >&2; exit 2; }
}

if [ -z "$control" ]; then
  if ! compare_streams "$model" "$native"; then
    printf '%s\n' "$FAIL_LINE"
    exit 1
  fi
  exit 0
fi

if [ "$control" = none ]; then
  if ! compare_streams "$model" "$native"; then
    printf '%s\n' "$FAIL_LINE"
    exit 1
  fi
  exit 0
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/h4-compare.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

# Affirmative control: the unperturbed streams must agree before the mutation.
if ! compare_streams "$model" "$native" > "$tmp/baseline.txt"; then
  printf '%s\n' "$FAIL_LINE"
  exit 1
fi

src=
mut=
case $control in
  --control-word)   field=words;  src=$model;  mut=$tmp/model.obs;  mutate_stream "$model"  "$mut" word "$control_case" ;;
  --control-count)  field=count;  src=$native; mut=$tmp/native.obs; mutate_stream "$native" "$mut" count "$control_case" ;;
  --control-offset) field=offset; src=$native; mut=$tmp/native.obs; mutate_stream "$native" "$mut" offset "$control_case" ;;
  --control-reason) field=reason; src=$native; mut=$tmp/native.obs; mutate_stream "$native" "$mut" reason "$control_case" ;;
  --control-status) field=status; src=$native; mut=$tmp/native.obs; mutate_stream "$native" "$mut" status "$control_case" ;;
esac

m=$model; n=$native
[ -f "$tmp/model.obs" ] && m=$tmp/model.obs
[ -f "$tmp/native.obs" ] && n=$tmp/native.obs

# The mutation must change the stream it is applied to, and the comparison must
# reject the changed stream. Either failure means the control did not
# demonstrate detection, and is reported as such rather than as a mismatch.
undetected() { printf 'control-undetected case=%s field=%s\n' "$1" "$2"; exit 2; }
if cmp -s "$src" "$mut"; then
  undetected "$control_case" "$field"
fi

if compare_streams "$m" "$n" > "$tmp/mutated.txt"; then
  undetected "$control_case" "$field"
fi
printf '%s\n' "$FAIL_LINE"
exit 1
