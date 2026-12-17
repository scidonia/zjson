#!/usr/bin/env bash
# Read-only cross-check of the pinned walk source and C helper declarations
# against the transcription in SourceModel/Ast.lean.  It checks the two
# sha256 pins, the nine recorded call lines, the line 391 branch assignments,
# the pinned `b` selection, and the five helper signatures/arities.
#
# usage: pinned_args.sh [walk.zig] [c_helpers.c]
set -uo pipefail

WALK=${1:-/tmp/walk.zig}
HELP=${2:-/tmp/c_helpers.c}

WALK_SHA=586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845
HELP_SHA=8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394

fail=0
ok()  { echo "ok $*"; }
bad() { echo "FAIL $*" >&2; fail=1; }

for f in "$WALK" "$HELP"; do
  if [ ! -r "$f" ]; then bad "missing input: $f"; fi
done
if [ "$fail" -ne 0 ]; then exit "$fail"; fi

norm_line() { sed -n "${1}p" "$2" | tr -s '[:space:]' ' ' | sed 's/^ //; s/ $//'; }
check_line() {
  local n=$1 want=$2 got
  got=$(norm_line "$n" "$WALK")
  if [[ "$got" == *"$want"* ]]; then ok "walk.zig:$n"; else bad "walk.zig:$n missing: $want"; fi
}
check_sha() {
  local f=$1 want=$2 got
  got=$(sha256sum "$f" | awk '{print $1}')
  if [ "$got" = "$want" ]; then ok "sha256 $(basename "$f") $got"; else bad "sha256 $f: $got != $want"; fi
}

check_sha "$WALK" "$WALK_SHA"
check_sha "$HELP" "$HELP_SHA"

check_line 308 'llzig_validate_body(c.win, quote, close, c.xp, &c.xj, c.nxp, &reason, &off)'
check_line 319 'llzig_body_scan(bodyp, len, &at, &sur)'
check_line 347 'llzig_string_body(c.win, c.n, bodyp, len, c.scratch, &outn, c.xp, &c.xj, c.nxp, &err_off)'
check_line 366 'llzig_body_scan(c.scratch, outn, &nc, &sur)'
check_line 373 'llzig_source_offset(c.win, quote, close, nonchar_at)'
check_line 391 'llzig_body_scan(p, pn, &at, &sur)'
check_line 707 'llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off)'
check_line 735 'llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off)'
check_line 744 'llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off)'

check_line 787 'const b: [*]const u8 = if (cfg.padded_base) win else doc;'

check_line 380 'if (form == 1) {'
check_line 381 'p = bodyp;'
check_line 382 'pn = len;'
check_line 384 '} else {'
check_line 385 'p = c.scratch;'
check_line 386 'pn = outn;'

check_sig() {
  local file=$1 name=$2 want=$3 decl inside ret count i
  local -a params
  decl=$(awk -v n="$name" 'index($0, n "(") {f=1} f {printf "%s ", $0} f && /\)[[:space:]]*\{/ {exit}' "$file")
  if [ -z "$decl" ]; then bad "$name: definition not found"; return; fi
  ret=$(printf '%s' "$decl" | sed -E "s/[[:space:]]*${name}\(.*//" | sed 's/^ *//; s/ *$//')
  case "$ret" in
    int|void|unsigned|uint64_t) ok "$name C return $ret" ;;
    *) bad "$name unexpected return type: '$ret'" ;;
  esac
  inside=$(printf '%s' "$decl" | sed -E "s/.*${name}\(//; s/\)[[:space:]]*\{.*//" | tr -s '[:space:]' ' ')
  if [ -z "$(printf '%s' "$inside" | tr -d ' ')" ]; then
    count=0
  else
    count=$(awk -F',' '{print NF}' <<<"$inside")
  fi
  if [ "$count" = "$want" ]; then ok "$name arity $count"; else bad "$name arity $count != $want"; fi
  IFS=',' read -r -a params <<<"$inside"
  for ((i = 0; i < count; i++)); do
    local param="${params[$i]}"
    param=$(printf '%s' "$param" | sed 's/^ *//; s/ *$//')
    if [[ "$param" =~ ^(const[[:space:]]+)?(uint8_t|uint32_t|uint64_t)[[:space:]]*\*[[:space:]]*[A-Za-z_][A-Za-z0-9_]*$ ]] ||
       [[ "$param" =~ ^(uint8_t|uint32_t|uint64_t)[[:space:]]+[A-Za-z_][A-Za-z0-9_]*$ ]] ||
       [[ "$param" =~ ^int[[:space:]]*\*[[:space:]]*[A-Za-z_][A-Za-z0-9_]*$ ]]; then
      :
    else
      bad "$name unsupported parameter type: '$param'"
    fi
  done
}

check_sig "$HELP" llzig_string_body 10
check_sig "$HELP" llzig_gap_recover 8
check_sig "$HELP" llzig_body_scan 4
check_sig "$HELP" llzig_source_offset 4
check_sig "$HELP" llzig_validate_body 8

if [ "$fail" -ne 0 ]; then
  echo "pinned-source check FAILED" >&2
  exit 1
fi
echo "pinned-source check passed (walk $WALK_SHA, helpers $HELP_SHA)"
