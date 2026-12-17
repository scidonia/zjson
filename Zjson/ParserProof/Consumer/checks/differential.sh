#!/usr/bin/env bash
# Scenario: the tracked kernel consumer differential gate reports agreement on
# every case-table row, matches the recorded observation bytes, fails each
# single-field control for its named field, and passes the no-op control.
#
# Run from the repository root:
#
#   bash Zigolean/ParserProof/Consumer/checks/differential.sh
#
# The scenario starts the tracked gate (checks/verify.sh) once with a fresh work
# directory under /tmp and asserts on the gate's emitted lines. It does not call
# the runner, the comparator, or either observation side directly. It prints one
# PASS or FAIL line per assertion and exits zero only when every assertion holds.
set -uo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)"
cd "$root"

export LC_ALL=C

consumer=Zigolean/ParserProof/Consumer
gate=$consumer/checks/verify.sh
table=$consumer/cases.tsv
exp=$consumer/expected

failures=0
report_pass() { printf 'PASS %s\n' "$1"; }
report_fail() { printf 'FAIL %s\n' "$1"; failures=$((failures + 1)); }

for path in "$gate" "$table" "$exp/observations.sha256" source-verification/pin.env; do
  [ -f "$path" ] || { printf 'FAIL setup missing fixture %s\n' "$path"; exit 2; }
done

# shellcheck source=../../../../source-verification/pin.env
. source-verification/pin.env
pin_commit=${LEAN_LLVM_COMMIT:-}
case $pin_commit in
  [0-9a-f][0-9a-f]*) ;;
  *) printf 'FAIL setup pin.env does not name a kernel commit\n'; exit 2 ;;
esac

model_sha=$(awk '$2 == "model.obs" { print $1 }' "$exp/observations.sha256")
native_sha=$(awk '$2 == "native.obs" { print $1 }' "$exp/observations.sha256")
for sha in "$model_sha" "$native_sha"; do
  printf '%s' "$sha" | grep -Eq '^[0-9a-f]{64}$' ||
    { printf 'FAIL setup expected/observations.sha256 is malformed\n'; exit 2; }
done

mapfile -t names < <(awk -F'\t' '!/^#/ && NF && $1 != "name" { print $1 }' "$table")
mapfile -t classes < <(awk -F'\t' '!/^#/ && NF && $1 != "name" { print $3 }' "$table")
rows=${#names[@]}

CONSUMER_OUT=$(mktemp -d /tmp/h4-contract.XXXXXX) ||
  { printf 'FAIL setup cannot create a work directory under /tmp\n'; exit 2; }
case $CONSUMER_OUT in
  /tmp/*) ;;
  *) printf 'FAIL setup work directory is not under /tmp\n'; exit 2 ;;
esac
export CONSUMER_OUT
printf 'workdir: fresh under /tmp\n'

gate_out=$(bash "$gate" 2>&1)
gate_rc=$?

if [ "$gate_rc" -eq 0 ]; then
  report_pass gate-exit
else
  report_fail "gate-exit verify.sh exited $gate_rc"
fi

pin_re="^pin: commit=$pin_commit .* kernel_rows=[1-9][0-9]* verified\$"
if printf '%s\n' "$gate_out" | grep -Eq "$pin_re"; then
  report_pass "pin commit=$pin_commit"
else
  report_fail "pin no line names commit $pin_commit with a positive kernel_rows count"
fi

lean_re='^lean: path=/nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4\.35\.0/bin/[^ ]+ version=Lean \(version 4\.35\.0, Release\)$'
if printf '%s\n' "$gate_out" | grep -Eq "$lean_re"; then
  report_pass "lean version=4.35.0"
else
  report_fail "lean no line names the pinned Lean 4.35.0 bin path and version"
fi

cc_re='^cc: path=/nix/store/1pin5ppvqb4k98yms7xw7xpwb88gilwh-gcc-wrapper-15\.3\.0/bin/[^ ]+ version=.*15\.3\.0.*$'
if printf '%s\n' "$gate_out" | grep -Eq "$cc_re"; then
  report_pass "cc version=15.3.0"
else
  report_fail "cc no line names the pinned GCC 15.3.0 bin path and version"
fi

if printf '%s\n' "$gate_out" | grep -Fqx 'nm: undefined symbols are libc/libm only'; then
  report_pass "nm undefined symbols are libc/libm only"
else
  report_fail "nm undefined-symbol gate not observed"
fi

if printf '%s\n' "$gate_out" | grep -Fqx 'axioms: allowed set only, no sorryAx'; then
  report_pass "axioms allowed set only, no sorryAx"
else
  report_fail "axioms allowed-set gate not observed"
fi

accept=0 limit=0 reject=0
for ((i = 0; i < rows; i++)); do
  case ${classes[$i]} in
    accept) accept=$((accept + 1)) ;;
    limit) limit=$((limit + 1)) ;;
    reject) reject=$((reject + 1)) ;;
    *) reject=-1 ;;
  esac
done
{
  for ((i = 0; i < rows; i++)); do
    printf 'agree case=%s class=%s\n' "${names[$i]}" "${classes[$i]}"
  done
} | sort -u > "$CONSUMER_OUT/agree-expected.txt"
printf '%s\n' "$gate_out" | grep '^agree case=' | sort -u > "$CONSUMER_OUT/agree-observed.txt"
differential_ok=0
if [ "$rows" -eq 17 ] && [ "$accept" -eq 7 ] && [ "$limit" -eq 1 ] && [ "$reject" -eq 9 ]; then
  if cmp -s "$CONSUMER_OUT/agree-expected.txt" "$CONSUMER_OUT/agree-observed.txt" &&
     printf '%s\n' "$gate_out" | grep -Fqx 'compare: 17 rows agree, 0 divergences pinned'; then
    differential_ok=1
  fi
fi
if [ "$differential_ok" -eq 1 ]; then
  report_pass "differential compare: 17 rows agree, 0 divergences pinned"
else
  mismatch=$(printf '%s\n' "$gate_out" | grep -E '^mismatch case=[^ ]+ field=[a-z]+$' | head -n1)
  if [ -n "$mismatch" ]; then
    report_fail "differential agreement not observed ($mismatch)"
  else
    report_fail "differential compare: 17 rows agree, 0 divergences pinned not observed"
  fi
fi

observations_ok=1
printf '%s\n' "$gate_out" | grep -Fqx 'model.obs: OK' || observations_ok=0
printf '%s\n' "$gate_out" | grep -Fqx 'native.obs: OK' || observations_ok=0
if [ "$observations_ok" -eq 1 ]; then
  report_pass "observations model.obs: OK native.obs: OK"
else
  report_fail "observations recorded observation hashes not confirmed"
fi

controls_ok=1
for verdict in \
  '--control-word: exit 1 field=words' \
  '--control-count: exit 1 field=count' \
  '--control-offset: exit 1 field=offset' \
  '--control-reason: exit 1 field=reason' \
  '--control-status: exit 1 field=status'
do
  printf '%s\n' "$gate_out" | grep -Fqx -- "$verdict" || controls_ok=0
done
printf '%s\n' "$gate_out" | grep -Fqx 'controls: 5/5 failed as required; control-none: ok' ||
  controls_ok=0
if [ "$controls_ok" -eq 1 ]; then
  report_pass "controls 5/5 failed as required; control-none: ok"
else
  report_fail "controls named control verdicts not observed"
fi

final_line="verify: OK native.obs=$native_sha model.obs=$model_sha"
if printf '%s\n' "$gate_out" | grep -Fqx "$final_line"; then
  report_pass "verify-final $final_line"
else
  report_fail "verify-final recorded observation hashes not confirmed"
fi

[ "$failures" -eq 0 ] || exit 1
exit 0
