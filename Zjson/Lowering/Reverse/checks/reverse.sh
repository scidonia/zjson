#!/usr/bin/env bash
# Check for the in-place reversal item: the emitted body, the reversal contract,
# the loop invariant, the two-node witness, and the source hygiene.
#
# Run from the repository root, inside the pinned dev shell as the other
# drivers are:
#
#   nix develop --offline -c bash Zigolean/Lowering/Reverse/checks/reverse.sh
#
# (`ZIGOLEAN_LAKE_CMD` overrides the lake command for a host whose dev shell
# cannot be realised, e.g. `ZIGOLEAN_LAKE_CMD=lake` with a store-path wrapper.)
#
# The script builds the two reversal modules and the check module, re-elaborates
# all three so their `#print axioms` report is emitted, and scans the reversal
# Lean sources for a `sorry` or an `axiom` declaration. The scan and the axiom
# reader are each exercised on control files first, so a detector that matches
# nothing — or a reader that accepts a forbidden axiom — is a failure rather
# than a silent pass.
#
# On success it prints `PASS` and exits zero; a failed step prints its captured
# output and exits nonzero.
set -uo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)"
cd "$root"

lake_cmd=${ZIGOLEAN_LAKE_CMD:-"nix develop --offline -c lake"}

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

fail() {
  printf 'reverse: FAIL: %s\n' "$*" >&2
  for f in "$tmp"/*.log; do
    [ -e "$f" ] || continue
    printf -- '--- %s ---\n' "$(basename "$f")" >&2
    cat "$f" >&2
  done
  exit 1
}

modules=(
  Zigolean.Representation.Reverse
  Zigolean.Lowering.Reverse.Basic
  Zigolean.Lowering.Reverse.checks.Reverse
)

$lake_cmd build "${modules[@]}" > "$tmp/build.log" 2>&1 ||
  fail "lake build ${modules[*]} exited nonzero"
grep -q '^error' "$tmp/build.log" && fail "the build log contains an error"

# The hygiene detector: a `sorry` or an `axiom` declaration token. Every input
# must exist, and two control files must match, before a clean result on the
# checked sources counts.
detect() {
  local f
  for f in "$@"; do
    [ -f "$f" ] || fail "hygiene scan is missing $f"
  done
  grep -nE '\b(sorry|axiom)\b' "$@" || true
}
mkdir -p "$tmp/controls"
printf 'theorem controlSorry : True := by\n  sorry\n' > "$tmp/controls/sorry.lean"
printf 'axiom controlAxiom : True\n' > "$tmp/controls/axiom.lean"
for control in "$tmp/controls/sorry.lean" "$tmp/controls/axiom.lean"; do
  [ -n "$(detect "$control")" ] || fail "the hygiene detector did not match control $control"
done

# Every Lean source of the reversal: the contract module and the whole
# lowering directory, so a new file under it cannot escape the scan.
mapfile -t checked < <(
  printf '%s\n' Zigolean/Representation/Reverse.lean
  find Zigolean/Lowering/Reverse -name '*.lean' -type f | sort
)
hits="$(detect "${checked[@]}")"
[ -z "$hits" ] || fail "hygiene scan found a sorry or axiom declaration:
$hits"

# The axiom report: re-elaborate each module so its `#print axioms` lines are
# emitted, then require every reported set to lie within the repository's
# allowed three. A line naming another axiom, `sorryAx` included, is a failure.
allowed="propext Classical.choice Quot.sound"

check_axioms() {
  local log="$1" line set token
  while IFS= read -r line; do
    case "$line" in
      *"depends on axioms:"*)
        set="${line#*\[}"; set="${set%\]*}"
        for token in $set; do
          token="${token%,}"
          case " $allowed " in
            *" $token "*) ;;
            *) fail "axiom report names a forbidden axiom: $line" ;;
          esac
        done
        ;;
      *"does not depend on any axioms"*) ;;
      *sorryAx*) fail "axiom report names sorryAx: $line" ;;
    esac
  done < "$log"
  grep -q 'depends on axioms:\|does not depend on any axioms' "$log" ||
    fail "no axiom report was emitted by $log"
}

# The two modules carry the `#print axioms` report; the check module carries no
# named declaration to report, so its re-elaboration only has to succeed.
for module in Zigolean/Representation/Reverse.lean Zigolean/Lowering/Reverse/Basic.lean; do
  log="$tmp/$(printf '%s' "$module" | tr '/' '-').log"
  $lake_cmd env lean "$module" > "$log" 2>&1 ||
    fail "re-elaborating $module failed"
  grep -q '^error' "$log" && fail "re-elaborating $module reported an error"
  check_axioms "$log"
done
$lake_cmd env lean Zigolean/Lowering/Reverse/checks/Reverse.lean \
  > "$tmp/checks.log" 2>&1 || fail "re-elaborating the check module failed"
grep -q '^error' "$tmp/checks.log" && fail "the check module reported an error"

# Affirmative control for the axiom reader: a file whose theorem uses an axiom
# outside the allowed set must be rejected by the same reader.
printf 'axiom controlExtra : True\ntheorem controlUses : True := controlExtra\n#print axioms controlUses\n' \
  > "$tmp/controls/axioms.lean"
$lake_cmd env lean "$tmp/controls/axioms.lean" > "$tmp/control-axioms.log" 2>&1 || true
grep -q 'controlExtra' "$tmp/control-axioms.log" ||
  fail "the axiom reader did not see the control axiom"
if ( check_axioms "$tmp/control-axioms.log" ) >/dev/null 2>&1; then
  fail "the axiom reader accepted an out-of-set axiom"
fi

printf 'PASS\n'
