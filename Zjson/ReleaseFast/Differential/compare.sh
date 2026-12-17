#!/usr/bin/env bash
# Compare the native and model observation streams through the layered rules,
# and run the mutating controls.
#
#   bash Zigolean/ReleaseFast/Differential/compare.sh
#   bash Zigolean/ReleaseFast/Differential/compare.sh --control-none
#   bash Zigolean/ReleaseFast/Differential/compare.sh --control-word <case>
#   bash Zigolean/ReleaseFast/Differential/compare.sh --control-count <case>
#   bash Zigolean/ReleaseFast/Differential/compare.sh --control-offset <case>
#   bash Zigolean/ReleaseFast/Differential/compare.sh --control-reason <case>
#   bash Zigolean/ReleaseFast/Differential/compare.sh --control-status <case>
#   bash Zigolean/ReleaseFast/Differential/compare.sh --control-arm <case>
#   bash Zigolean/ReleaseFast/Differential/compare.sh --control-stage <case>
#   bash Zigolean/ReleaseFast/Differential/compare.sh --control-public <case>
#
# Inputs default to the run's work directory and may be overridden:
# R6_OUT, R6_NATIVE, R6_MODEL, R6_CASES, R6_STAGE, R6_COMPARE. A control first
# requires the unperturbed comparison to agree, then mutates one field, requires
# the mutation to change its stream, and requires the comparison to reject it
# for that field. A mutation the comparison does not reject prints
# `control-undetected case=<case> field=<field>` and exits 2.
set -euo pipefail

cd "$(dirname "$0")/../../.."
root=$(pwd)

d=Zigolean/ReleaseFast/Differential
out=${R6_OUT:-/tmp/r6-differential-out}
model=${R6_MODEL:-$out/model.obs}
native=${R6_NATIVE:-$out/native.obs}
table=${R6_CASES:-$d/cases.tsv}
stage=${R6_STAGE:-$out/stage.dump}
cmpfile=${R6_COMPARE:-$d/expected/comparisons.tsv}

die_setup() { printf 'compare: %s\n' "$*" >&2; exit 2; }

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
    --control-word|--control-count|--control-offset|--control-reason|--control-status|--control-arm|--control-stage|--control-refusal|--control-public)
      [ -z "$control" ] && [ "$#" -ge 2 ] || die_setup "unknown or incomplete control"
      control=$1
      control_case=$2
      shift 2
      ;;
    *) die_setup "unknown or incomplete control" ;;
  esac
done

[ -f "$table" ] || die_setup "missing $table"
[ -f "$cmpfile" ] || die_setup "missing $cmpfile"
[ -f "$native" ] || die_setup "missing $native"
[ -f "$model" ] || die_setup "missing $model"

# --- the case table ----------------------------------------------------------
declare -a names=() classes=()
declare -A fixture=()
row=0
while IFS=$'\t' read -r name path cls depth nbytes _sha; do
  case $name in \#*|name|'') continue ;; esac
  names[$row]=$name
  classes[$row]=$cls
  fixture[$name]=$path
  row=$((row + 1))
done < "$table"
rows=$row
[ "$rows" -gt 0 ] || die_setup "empty case table"

# --- the comparison table ----------------------------------------------------
declare -A verdict=() pin=() seen_row=()
# The verdict vocabulary is `agree` and `stage-only`; the summary's
# `divergences pinned` counter stays at zero for its consumers.
divergences=0; staged=0; agree=0
while IFS=$'\t' read -r name verdict_v layer_v pin_v extra; do
  [ -z "$name" ] && continue
  case $name in \#*|case) continue ;; esac
  if [ -n "${extra:-}" ] || [ -z "${verdict_v:-}" ] || [ -z "${layer_v:-}" ]; then
    die_setup "malformed comparison row for $name"
  fi
  [ -z "${seen_row[$name]:-}" ] || die_setup "duplicate comparison row for $name"
  seen_row[$name]=1
  verdict[$name]=$verdict_v
  pin[$name]=${pin_v:-}
  case $verdict_v in
    agree) agree=$((agree + 1)) ;;
    stage-only) staged=$((staged + 1)) ;;
    *) die_setup "unknown verdict $verdict_v for $name" ;;
  esac
done < "$cmpfile"
for ((i = 0; i < rows; i++)); do
  [ -n "${seen_row[${names[$i]}]:-}" ] || die_setup "no comparison row for ${names[$i]}"
done

field_of() { # line key
  printf '%s\n' "$1" | tr '\t' '\n' | awk -F= -v k="$2" '$1 == k { print $2; exit }'
}

words_count() { # words string -> number of words
  local w=$1
  if [ -z "$w" ]; then printf '0'; return; fi
  awk -F, '{ print NF }' <<< "$w"
}

is_public_status() {
  case $1 in ok|invalid|inputTooLong|depthExceeded|outOfCapacity|noMemory) return 0 ;; esac
  return 1
}
is_public_reason() {
  case $1 in none|unexpectedEnd|unexpectedByte|badLiteral|badNumber|unterminatedString|badEscape|badUtf8|unpairedSurrogate|noncharacter|controlCharacter|expectedColon|expectedComma|expectedCloseBracket|expectedCloseBrace|trailingData|byteOrderMark) return 0 ;; esac
  return 1
}
is_exposed_status() {
  case $1 in unstaged) return 0 ;; esac
  is_public_status "$1"
}
is_walk_result() {
  case $1 in ok|invalid|limit|aborted|none) return 0 ;; esac
  return 1
}
is_arm() {
  case $1 in empty|nopol|pol|none) return 0 ;; esac
  return 1
}

# --- one comparison ----------------------------------------------------------
FAIL_LINE=
mismatch() { FAIL_LINE="mismatch case=$1 field=$2"; return 1; }

# Parses a native observation line into N_* globals.
parse_native() {
  local line=$1
  IFS=$'\t' read -r -a p <<< "$line"
  [ "${#p[@]}" -eq 21 ] || return 1
  [ "${p[0]}" = case ] || return 1
  N_NAME=${p[1]}
  N_CLASS=${p[2]#class=}
  N_ARM=${p[3]#arm=}
  N_STATUS=${p[4]#status=}
  N_REASON=${p[5]#reason=}
  N_OFFSET=${p[6]#offset=}
  N_COUNT=${p[7]#count=}
  N_WORDS=${p[8]#words=}
  N_FOUND=${p[9]#found=}
  N_LIT=${p[10]#lit=}
  N_WRESULT=${p[11]#wresult=}
  N_WREASON=${p[12]#wreason=}
  N_WOFFSET=${p[13]#woffset=}
  N_WCOUNT=${p[14]#wcount=}
  N_WREFUSE=${p[15]#wrefuse=}
  N_WCANARY=${p[16]#wcanary=}
  N_WSCRATCH=${p[17]#wscratch=}
  N_WRITEHIGH=${p[18]#writehigh=}
  N_PFOLD=${p[19]#pfold=}
  N_STAGE=${p[20]#stage=}
  [[ ${p[2]} == class=* && ${p[3]} == arm=* && ${p[4]} == status=* &&
     ${p[5]} == reason=* && ${p[6]} == offset=* && ${p[7]} == count=* &&
     ${p[8]} == words=* && ${p[9]} == found=* && ${p[10]} == lit=* &&
     ${p[11]} == wresult=* && ${p[12]} == wreason=* && ${p[13]} == woffset=* &&
     ${p[14]} == wcount=* && ${p[15]} == wrefuse=* && ${p[16]} == wcanary=* &&
     ${p[17]} == wscratch=* && ${p[18]} == writehigh=* && ${p[19]} == pfold=* &&
     ${p[20]} == stage=* ]] || return 1
  is_public_status "$N_STATUS" || return 1
  is_public_reason "$N_REASON" || return 1
  is_walk_result "$N_WRESULT" || return 1
  is_arm "$N_ARM" || return 1
  [[ $N_OFFSET =~ ^[0-9]+$ && $N_COUNT =~ ^[0-9]+$ &&
     $N_WOFFSET =~ ^[0-9]+$ && $N_WCOUNT =~ ^[0-9]+$ &&
     $N_WRITEHIGH =~ ^[0-9]+$ ]] || return 1
  [ -z "$N_WORDS" ] || [[ $N_WORDS =~ ^[0-9a-f]{16}(,[0-9a-f]{16})*$ ]] || return 1
  case $N_WRESULT in
    ok) [ "$N_WCANARY" = ok ] || [ "$N_WCANARY" = n/a ] || return 1 ;;
  esac
  return 0
}

# Parses a model observation line into M_* globals.
parse_model() {
  local line=$1
  IFS=$'\t' read -r -a p <<< "$line"
  [ "${#p[@]}" -eq 16 ] || return 1
  [ "${p[0]}" = case ] || return 1
  M_NAME=${p[1]}
  M_CLASS=${p[2]#class=}
  M_ARM=${p[3]#arm=}
  M_STATUS=${p[4]#status=}
  M_REASON=${p[5]#reason=}
  M_OFFSET=${p[6]#offset=}
  M_COUNT=${p[7]#count=}
  M_WORDS=${p[8]#words=}
  M_REFUSAL=${p[9]#refusal=}
  M_STAGE=${p[10]#stage=}
  M_STAGEFIRST=${p[11]#stagefirst=}
  M_CFG=${p[12]#cfg=}
  M_PSTATUS=${p[13]#pstatus=}
  M_PREASON=${p[14]#preason=}
  M_POFFSET=${p[15]#poffset=}
  [[ ${p[2]} == class=* && ${p[3]} == arm=* && ${p[4]} == status=* &&
     ${p[5]} == reason=* && ${p[6]} == offset=* && ${p[7]} == count=* &&
     ${p[8]} == words=* && ${p[9]} == refusal=* && ${p[10]} == stage=* &&
     ${p[11]} == stagefirst=* && ${p[12]} == cfg=* &&
     ${p[13]} == pstatus=* && ${p[14]} == preason=* &&
     ${p[15]} == poffset=* ]] || return 1
  case $M_STATUS in
    ok|invalid|limit|aborted|unstaged) ;;
    *) return 1 ;;
  esac
  is_exposed_status "$M_PSTATUS" || return 1
  is_public_reason "$M_PREASON" || return 1
  [[ $M_OFFSET =~ ^[0-9]+$ && $M_COUNT =~ ^[0-9]+$ &&
     $M_POFFSET =~ ^[0-9]+$ ]] || return 1
  [ -z "$M_WORDS" ] || [[ $M_WORDS =~ ^[0-9a-f]{16}(,[0-9a-f]{16})*$ ]] || return 1
  case $M_STAGE in agree|diverge|absent) ;; *) return 1 ;; esac
  return 0
}

compare_streams() {
  local nfile=$1 mfile=$2 sfile=$3
  local -a nlines=() mlines=()
  local -A arm_seen=() cls_seen=() name_seen=()
  local i name cls nline mline dline d_arm d_nxp d_anyhi d_hasxp d_export d_vpolicy
  local d_rule runtime_policy expected_export
  local buffer=
  local -A dump_line=()

  FAIL_LINE=
  if [ -f "$sfile" ]; then
    while IFS= read -r dline_raw; do
      [ -z "$dline_raw" ] && continue
      IFS=$'\t' read -r -a dp <<< "$dline_raw"
      [ "${dp[0]:-}" = case ] || { mismatch - stage-shape || return 1; }
      dump_line[${dp[1]}]=$dline_raw
    done < "$sfile"
  fi
  mapfile -t nlines < "$nfile" || return 1
  mapfile -t mlines < "$mfile" || return 1
  [ "${#nlines[@]}" -eq "$rows" ] || { mismatch - shape || return 1; }
  [ "${#mlines[@]}" -eq "$rows" ] || { mismatch - shape || return 1; }

  for ((i = 0; i < rows; i++)); do
    name=${names[$i]}
    cls=${classes[$i]}
    nline=${nlines[$i]}
    mline=${mlines[$i]}

    parse_native "$nline" || { mismatch "$name" shape || return 1; }
    [ "$N_NAME" = "$name" ] || { mismatch "$name" name || return 1; }
    [ "$N_CLASS" = "$cls" ] || { mismatch "$name" class || return 1; }
    parse_model "$mline" || { mismatch "$name" shape || return 1; }
    [ "$M_NAME" = "$name" ] || { mismatch "$name" name || return 1; }
    [ "$M_CLASS" = "$cls" ] || { mismatch "$name" class || return 1; }
    [ -f "${fixture[$name]}" ] || { mismatch "$name" fixture || return 1; }

    [ -z "${name_seen[$name]:-}" ] || { mismatch "$name" shape || return 1; }
    name_seen[$name]=1
    arm_seen[$N_ARM]=$(( ${arm_seen[$N_ARM]:-0} + 1 ))
    cls_seen[$cls]=$(( ${cls_seen[$cls]:-0} + 1 ))

    if [ "$cls" = stage ]; then
      [ -z "${dump_line[$name]:-}" ] || { mismatch "$name" stage || return 1; }
      [ "$N_ARM" = none ] || { mismatch "$name" arm || return 1; }
      [ "$M_ARM" = none ] || { mismatch "$name" arm || return 1; }
      [ "$N_STAGE" = refused ] || { mismatch "$name" stage || return 1; }
      [ "$M_STAGE" = absent ] || { mismatch "$name" stagefirst || return 1; }
      [ "$N_WRESULT" = none ] || { mismatch "$name" wresult || return 1; }
      [ -z "$N_WORDS" ] || { mismatch "$name" words || return 1; }
      [ "$N_WCANARY" = n/a ] || { mismatch "$name" canary || return 1; }
      [ "$N_WSCRATCH" = n/a ] || { mismatch "$name" scratch || return 1; }
      [ "$N_PFOLD" = n/a ] || { mismatch "$name" pfold || return 1; }
      [ "$M_STATUS" = unstaged ] || { mismatch "$name" status || return 1; }
      [ "$M_PSTATUS" = unstaged ] || { mismatch "$name" status || return 1; }
      [ "$M_PREASON" = none ] || { mismatch "$name" reason || return 1; }
      [ "$M_POFFSET" = 0 ] || { mismatch "$name" offset || return 1; }
      [ "${verdict[$name]}" = stage-only ] || { mismatch "$name" verdict || return 1; }
      local npin=${pin[$name]}
      local want=${npin#native=}
      [ "$N_STATUS/$N_REASON/$N_OFFSET" = "$want" ] ||
        { mismatch "$name" pinned || return 1; }
      buffer+="stage-only case=$name class=$cls arm=$N_ARM"$'\n'
      continue
    fi

    # A non-stage case must have been staged, dumped, and carry a dump line.
    [ "$N_STAGE" = dumped ] || { mismatch "$name" stage || return 1; }
    [ "$M_STAGE" != absent ] || { mismatch "$name" stagefirst || return 1; }
    dline=${dump_line[$name]:-}
    [ -n "$dline" ] || { mismatch "$name" stage || return 1; }
    d_arm=$(field_of "$dline" arm)
    d_nxp=$(field_of "$dline" nxp)
    d_anyhi=$(field_of "$dline" anyhi)
    d_hasxp=$(field_of "$dline" hasxp)
    d_export=$(field_of "$dline" export)
    d_vpolicy=$(field_of "$dline" vpolicy)
    [ -n "$d_nxp" ] && [ -n "$d_anyhi" ] || { mismatch "$name" stage || return 1; }

    # 1. Staged-input layer.
    [ "$M_STAGE" = agree ] || { mismatch "$name" stagefirst || return 1; }
    [ "$M_STAGEFIRST" = none ] || { mismatch "$name" stagefirst || return 1; }

    # 2. Walk layer and 3. public-outcome layer, by class.
    case ${verdict[$name]} in
      agree)
        case $cls in
          accept)
            [ "$N_STATUS" = ok ] || { mismatch "$name" status || return 1; }
            [ "$M_STATUS" = ok ] || { mismatch "$name" status || return 1; }
            [ "$N_WRESULT" = ok ] || { mismatch "$name" wresult || return 1; }
            [ "$N_REASON" = none ] || { mismatch "$name" reason || return 1; }
            [ "$N_OFFSET" = 0 ] || { mismatch "$name" offset || return 1; }
            [ "$N_WREASON" = none ] || { mismatch "$name" wreason || return 1; }
            [ "$N_WOFFSET" = 0 ] || { mismatch "$name" woffset || return 1; }
            [ "$M_REASON" = none ] || { mismatch "$name" reason || return 1; }
            [ "$M_OFFSET" = 0 ] || { mismatch "$name" offset || return 1; }
            [ "$M_PSTATUS" = ok ] || { mismatch "$name" status || return 1; }
            [ "$M_PREASON" = none ] || { mismatch "$name" reason || return 1; }
            [ "$M_POFFSET" = 0 ] || { mismatch "$name" offset || return 1; }
            [ "$N_COUNT" = "$N_WCOUNT" ] || { mismatch "$name" count || return 1; }
            [ "$N_COUNT" = "$M_COUNT" ] || { mismatch "$name" count || return 1; }
            [ "$M_COUNT" = "$(words_count "$M_WORDS")" ] ||
              { mismatch "$name" count || return 1; }
            [ "$N_WCOUNT" = "$(words_count "$N_WORDS")" ] ||
              { mismatch "$name" count || return 1; }
            [ "$N_WORDS" = "$M_WORDS" ] || { mismatch "$name" words || return 1; }
            ;;
          reject)
            [ "$N_STATUS" = invalid ] || { mismatch "$name" status || return 1; }
            [ "$M_PSTATUS" = invalid ] || { mismatch "$name" status || return 1; }
            [ "$M_PREASON" = "$N_REASON" ] || { mismatch "$name" reason || return 1; }
            [ "$M_POFFSET" = "$N_OFFSET" ] || { mismatch "$name" offset || return 1; }
            case $N_WRESULT in invalid|aborted) ;;
              *) mismatch "$name" wresult || return 1 ;;
            esac
            [ "$M_STATUS" = "$N_WRESULT" ] || { mismatch "$name" status || return 1; }
            [ "$M_REASON" = "$N_WREASON" ] || { mismatch "$name" reason || return 1; }
            [ "$M_OFFSET" = "$N_WOFFSET" ] || { mismatch "$name" offset || return 1; }
            [ "$N_COUNT" = 0 ] || { mismatch "$name" count || return 1; }
            [ "$N_WCOUNT" = 0 ] || { mismatch "$name" count || return 1; }
            [ "$M_COUNT" = 0 ] || { mismatch "$name" count || return 1; }
            ;;
          limit)
            [ "$N_STATUS" = depthExceeded ] || { mismatch "$name" status || return 1; }
            [ "$M_STATUS" = limit ] || { mismatch "$name" status || return 1; }
            [ "$N_WRESULT" = limit ] || { mismatch "$name" wresult || return 1; }
            [ "$N_WREASON" = depthExceeded ] || { mismatch "$name" wreason || return 1; }
            [ "$M_REASON" = depthExceeded ] || { mismatch "$name" reason || return 1; }
            [ "$N_OFFSET" = "$N_WOFFSET" ] || { mismatch "$name" offset || return 1; }
            [ "$M_OFFSET" = "$N_WOFFSET" ] || { mismatch "$name" offset || return 1; }
            [ "$N_REASON" = none ] || { mismatch "$name" reason || return 1; }
            [ "$M_PSTATUS" = depthExceeded ] || { mismatch "$name" status || return 1; }
            [ "$M_PREASON" = none ] || { mismatch "$name" reason || return 1; }
            [ "$M_POFFSET" = "$N_OFFSET" ] || { mismatch "$name" offset || return 1; }
            [ "$M_COUNT" = 0 ] || { mismatch "$name" count || return 1; }
            ;;
          *) mismatch "$name" class || return 1 ;;
        esac
        [ "$N_WREFUSE" = "$M_REFUSAL" ] ||
          { mismatch "$name" refusal || return 1; }
        ;;
      *) mismatch "$name" verdict || return 1 ;;
    esac

    # 4. Memory layer.
    [ "$N_WCANARY" = ok ] || { mismatch "$name" canary || return 1; }
    [ "$N_WSCRATCH" = ok ] || { mismatch "$name" scratch || return 1; }
    [ "$N_PFOLD" = agree ] || { mismatch "$name" pfold || return 1; }

    # 5. Entry/mode layer: the observed arm is the dispatch rule's, the export
    # and the runtime policy are the arm's, and the model echoes the arm.
    if [ "$d_nxp" = 0 ] && [ "$d_anyhi" = 0 ]; then d_rule=empty
    elif [ "$d_anyhi" != 0 ]; then d_rule=pol
    else d_rule=nopol
    fi
    [ "$N_ARM" = "$d_rule" ] || { mismatch "$name" arm || return 1; }
    [ "$N_ARM" = "$d_arm" ] || { mismatch "$name" arm || return 1; }
    [ "$M_ARM" = "$N_ARM" ] || { mismatch "$name" arm || return 1; }
    case $N_ARM in
      empty) runtime_policy=0; expected_export=leanllvm_json_zig_walk_empty; expected_cfg=1,1,0,1,1 ;;
      nopol) runtime_policy=0; expected_export=leanllvm_json_zig_walk_val_nopol; expected_cfg=1,0,1,1,1 ;;
      pol)   runtime_policy=1; expected_export=leanllvm_json_zig_walk_val_pol; expected_cfg=1,0,1,1,1 ;;
    esac
    [ "$d_vpolicy" = "$runtime_policy" ] || { mismatch "$name" policy || return 1; }
    [ "$d_export" = "$expected_export" ] || { mismatch "$name" export || return 1; }
    [ "$d_hasxp" = 1 ] || { mismatch "$name" export || return 1; }
    [ "$M_CFG" = "$expected_cfg" ] || { mismatch "$name" cfg || return 1; }
    case ${verdict[$name]} in
      agree) buffer+="agree case=$name class=$cls arm=$N_ARM"$'\n' ;;
    esac
  done

  # Coverage requirements.
  [ "${arm_seen[empty]:-0}" -gt 0 ] || { mismatch - arm-coverage || return 1; }
  [ "${arm_seen[nopol]:-0}" -gt 0 ] || { mismatch - arm-coverage || return 1; }
  [ "${arm_seen[pol]:-0}" -gt 0 ] || { mismatch - arm-coverage || return 1; }
  [ "${cls_seen[accept]:-0}" -gt 0 ] || { mismatch - class-coverage || return 1; }
  [ "${cls_seen[reject]:-0}" -gt 0 ] || { mismatch - class-coverage || return 1; }
  [ "${cls_seen[limit]:-0}" -gt 0 ] || { mismatch - class-coverage || return 1; }
  [ "${cls_seen[stage]:-0}" -gt 0 ] || { mismatch - class-coverage || return 1; }
  for required in depth-128-accept depth-129-refuse depth-520-accept depth-521-refuse \
    utf8-plain utf8-anyhi-div escape-simple escape-unicode-bmp \
    escape-paired-surrogate refuse-unpaired-high refuse-unpaired-low \
    refuse-escaped-noncharacter refuse-control-raw \
    raw-noncharacter-multibyte-prefix raw-noncharacter-supplementary \
    raw-noncharacter-escaped utf8-anyhi-clean raw-noncharacter-precedence; do
    awk -F'\t' -v n="$required" '$1==n{found=1} END{exit !found}' "$table" ||
      { mismatch "$required" coverage || return 1; }
  done

  printf '%s' "$buffer"
  printf 'coverage arms empty=%s nopol=%s pol=%s none=%s\n' \
    "${arm_seen[empty]:-0}" "${arm_seen[nopol]:-0}" "${arm_seen[pol]:-0}" "${arm_seen[none]:-0}"
  printf 'coverage classes accept=%s reject=%s limit=%s stage=%s\n' \
    "${cls_seen[accept]:-0}" "${cls_seen[reject]:-0}" "${cls_seen[limit]:-0}" "${cls_seen[stage]:-0}"
  printf 'compare: %s agree, %s divergences pinned, %s stage-only\n' "$agree" "$divergences" "$staged"
  return 0
}

if [ -z "$control" ] || [ "$control" = none ]; then
  compare_streams "$native" "$model" "$stage" ||
    { printf '%s\n' "$FAIL_LINE"; exit 1; }
  exit 0
fi

# ------------------------------------------------------------------ controls
tmp=$(mktemp -d "${TMPDIR:-/tmp}/r6-compare.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

# Affirmative control: the unperturbed streams must agree first.
if ! compare_streams "$native" "$model" "$stage" > "$tmp/baseline.txt"; then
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
          local w=${p[8]#words=} first tail last newlast newfirst
          [ -n "$w" ] || die_setup "control-word case $want has no words"
          first=${w%%,*}
          tail=${w#"$first"}
          last=${first: -1}
          newlast=$(printf '%x' $(( (16#$last + 1) % 16 )))
          newfirst="${first:0:${#first}-1}$newlast"
          p[8]="words=$newfirst$tail"
          ;;
        count)
          p[7]="count=$(( ${p[7]#count=} + 1 ))"
          ;;
        offset)
          local num=${p[6]#offset=}
          p[6]="offset=$((num + 1))"
          ;;
        reason)
          local r=${p[5]#reason=}
          if [ "$r" = unexpectedByte ]; then r=badEscape; else r=unexpectedByte; fi
          p[5]="reason=$r"
          ;;
        status)
          p[4]="status=invalid"
          ;;
        public)
          [ "${p[13]:-}" = "pstatus=ok" ] ||
            die_setup "control-public case $want does not have pstatus=ok"
          p[13]="pstatus=invalid"
          ;;
        refusal)
          [ "${p[9]:-}" = "refusal=none,0" ] ||
            die_setup "control-refusal case $want does not have refusal=none,0"
          p[9]="refusal=noncharacter,0"
          ;;
        arm)
          local a=${p[3]#arm=}
          case $a in
            empty) p[3]="arm=nopol" ;;
            nopol) p[3]="arm=pol" ;;
            pol) p[3]="arm=nopol" ;;
            *) die_setup "control-arm case $want has no arm" ;;
          esac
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

mutated_native=$native
mutated_model=$model
mutated_stage=$stage
field=

case $control in
  --control-word)
    field=words
    mutate_field "$model" "$tmp/model.obs" word "$control_case"
    mutated_model=$tmp/model.obs
    ;;
  --control-count)
    field=count
    mutate_field "$native" "$tmp/native.obs" count "$control_case"
    mutated_native=$tmp/native.obs
    ;;
  --control-offset)
    field=offset
    mutate_field "$native" "$tmp/native.obs" offset "$control_case"
    mutated_native=$tmp/native.obs
    ;;
  --control-reason)
    field=reason
    mutate_field "$native" "$tmp/native.obs" reason "$control_case"
    mutated_native=$tmp/native.obs
    ;;
  --control-status)
    field=status
    mutate_field "$native" "$tmp/native.obs" status "$control_case"
    mutated_native=$tmp/native.obs
    ;;
  --control-arm)
    field=arm
    mutate_field "$native" "$tmp/native.obs" arm "$control_case"
    mutated_native=$tmp/native.obs
    ;;
  --control-refusal)
    field=refusal
    mutate_field "$model" "$tmp/model.obs" refusal "$control_case"
    mutated_model=$tmp/model.obs
    ;;
  --control-public)
    field=status
    mutate_field "$model" "$tmp/model.obs" public "$control_case"
    mutated_model=$tmp/model.obs
    ;;
  --control-stage)
    field=stagefirst
    # Change the first staged entry of the case's dump line, then re-run the
    # model against the mutated dump.
    line=$(awk -F'\t' -v n="$control_case" '$1=="case" && $2==n {print; exit}' "$stage")
    [ -n "$line" ] || die_setup "control-stage case $control_case has no dump line"
    ep=$(field_of "$line" ep)
    [ -n "$ep" ] || die_setup "control-stage case $control_case has no entry stream"
    first=${ep%%,*}
    epval=$((16#$first))
    newfirst=$(printf '%08x' $(( (epval + 1) % 4294967296 )))
    neweep="$newfirst${ep#"$first"}"
    : > "$tmp/stage.dump"
    while IFS= read -r dline || [ -n "$dline" ]; do
      [ -z "$dline" ] && continue
      IFS=$'\t' read -r -a p <<< "$dline"
      if [ "${p[1]:-}" = "$control_case" ]; then
        # Field 10 is the entry stream: case,name,n,nep,anyhi,hasxp,nxp,arm,
        # vpolicy,export,ep,xp.
        p[10]="ep=$neweep"
        dline="${p[0]}"
        for ((j = 1; j < ${#p[@]}; j++)); do dline+=$'\t'"${p[$j]}"; done
      fi
      printf '%s\n' "$dline" >> "$tmp/stage.dump"
    done < "$stage"
    if ! cmp -s "$stage" "$tmp/stage.dump"; then
      mutated_stage=$tmp/stage.dump
      if ! R6_CASES=$table R6_STAGE="$mutated_stage" \
            lake env lean --run "$d/ModelRunner.lean" > "$tmp/model.obs" 2> "$tmp/model.err"; then
        cat "$tmp/model.err" >&2
        die_setup "control-stage could not re-run the model"
      fi
      mutated_model=$tmp/model.obs
    fi
    ;;
  *) die_setup "unknown control" ;;
esac

# The mutation must have changed the intended stream.
case $control in
  --control-word|--control-refusal|--control-public) changed=0; cmp -s "$model" "$mutated_model" || changed=1 ;;
  --control-stage) changed=0; cmp -s "$stage" "$mutated_stage" || changed=1 ;;
  *) changed=0; cmp -s "$native" "$mutated_native" || changed=1 ;;
esac
if [ "$changed" -eq 0 ]; then
  printf 'control-undetected case=%s field=%s\n' "$control_case" "$field"
  exit 2
fi

set +e
compare_streams "$mutated_native" "$mutated_model" "$mutated_stage" \
  > "$tmp/control.out" 2>&1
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
