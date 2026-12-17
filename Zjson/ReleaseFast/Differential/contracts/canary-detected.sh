#!/usr/bin/env bash
# The native driver detects a corrupted canary word in the direct walk's tape
# and refuses the case by name.
#
#   bash Zigolean/ReleaseFast/Differential/contracts/canary-detected.sh
#
# The differential is run into a temporary work directory so the ordinary
# native observation for the case is available; the control writes the run's
# staging dump to a temporary file.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
d=Zigolean/ReleaseFast/Differential
table=$d/cases.tsv
name=empty-object
out=$(mktemp -d "${TMPDIR:-/tmp}/r6-canary-detected.XXXXXX")
trap 'rm -rf "$out"' EXIT

fail() { printf 'canary-detected: %s\n' "$*" >&2; exit 1; }

field_of() { # line key
  printf '%s\n' "$1" | tr '\t' '\n' | awk -F= -v k="$2" '$1 == k { print $2; exit }'
}

if ! R6_OUT=$out bash "$d/run.sh"; then
  fail "the differential run did not complete"
fi

# Given: the ordinary run leaves the direct walk's canary intact.
line=$(awk -F'\t' -v n="$name" '$1 == "case" && $2 == n { print; exit }' "$out/native.obs")
[ -n "$line" ] || fail "the native stream has no $name line"
[ "$(field_of "$line" wcanary)" = ok ] ||
  fail "$name ordinary native canary is '$(field_of "$line" wcanary)', want 'ok'"

# When: the driver's canary control runs.
set +e
"$out/r6-driver" --cases "$table" --dump "$out/control.dump" \
  --control-canary "$name" > "$out/canary.out" 2> "$out/canary.err"
rc=$?
set -e

# Then: it refuses the case, on stdout, by name.
[ "$rc" -eq 1 ] || fail "the canary control exited $rc, want 1"
[ "$(wc -l < "$out/canary.out")" -eq 1 ] ||
  fail "the canary control wrote $(wc -l < "$out/canary.out") stdout lines, want 1"
got=$(cat "$out/canary.out")
[ "$got" = "canary violated case=$name" ] ||
  fail "the canary control printed '$got', want 'canary violated case=$name'"

printf 'canary-detected: ok %s\n' "$got"
