#!/usr/bin/env bash
# Behavior contract for the release-record consistency check.
#
# A maintainer runs `bash Zigolean/ReleaseFast/Release/checks/release-record.sh`
# at the repository root.  This scenario copies the real checker and the files
# it reads into a temporary release tree, then checks the two-sided binding:
# every literal the release record must carry is removed from the record, and
# every literal the owning file must carry is removed from that owning file,
# so neither side can satisfy the check alone.  The matrix is:
#   1 intact record (exit 0, last line `release-record: ok`);
#   68 record-literal removals;
#   16 Public/Entry.lean removals (7 names plus the 9 bridge rows);
#   3 Public/Delivery.lean removals;
#   7 Benchmark/RECORD-V2.md removals;
#   4 Differential/PUBLIC-RECORD.md removals;
#   14 Public/Composition.lean removals;
#   5 Public/RealizationWiring.lean removals;
#   4 Public/WalkTermination.lean removals;
#   2 Public/RealizationAudit.lean removals;
#   7 stale-phrase injections into the record;
#   131 cases in total.
#
# Only the target literal's exact text is removed, not the whole line, so any
# literals co-located on that line stay present and the checker must name the
# removed target itself.  Only bash, coreutils and grep are used; the checker
# is invoked as a process and never an internal function.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)

checker_rel="Zigolean/ReleaseFast/Release/checks/release-record.sh"
record_rel="Zigolean/ReleaseFast/Release/RELEASE.md"
public_entry_rel="Zigolean/ReleaseFast/Public/Entry.lean"
delivery_rel="Zigolean/ReleaseFast/Public/Delivery.lean"
v2_rel="Zigolean/ReleaseFast/Benchmark/RECORD-V2.md"
public_record_rel="Zigolean/ReleaseFast/Differential/PUBLIC-RECORD.md"
composition_rel="Zigolean/ReleaseFast/Public/Composition.lean"
realization_wiring_rel="Zigolean/ReleaseFast/Public/RealizationWiring.lean"
walk_termination_rel="Zigolean/ReleaseFast/Public/WalkTermination.lean"
realization_audit_rel="Zigolean/ReleaseFast/Public/RealizationAudit.lean"

# The checker at its repository-relative path and every file it reads.
files=(
  "$checker_rel"
  "$record_rel"
  "Zigolean/ReleaseFast/Pin/Entry.lean"
  "Zigolean/ReleaseFast/Benchmark/RECORD.md"
  "$v2_rel"
  "Zigolean/ReleaseFast/Differential/RECORD.md"
  "$public_record_rel"
  "Zigolean/ReleaseFast/Policy/Refusal.lean"
  "Zigolean/ReleaseFast/Policy/Adapter.lean"
  "Zigolean/ReleaseFast/Boundary/Register.lean"
  "$public_entry_rel"
  "$delivery_rel"
  "$composition_rel"
  "$realization_wiring_rel"
  "$walk_termination_rel"
  "$realization_audit_rel"
)

# The literals each file must keep, as the checker requires them.
public_entry_literals=(
  'NativeEntryBridge'
  'nativeEntryContracts_of_bridge'
  'publicTarget_of_bridge'
  'bridgeFields_complete'
  'bridgeFields_named'
  'bridgeFields_pinned'
  'bridgeFields.length = 9'
  '| .overLimit => .abiObjectLayout'
  '| .run => .abiObjectLayout'
  '| .premises => .externContracts'
  '| .statusModel => .nativeDecisionAgreement'
  '| .statusEarly => .abiObjectLayout'
  '| .noAlloc => .abiObjectLayout'
  '| .utf8RefusalReplay => .adapterRefusalReplay'
  '| .layout => .abiObjectLayout'
  '| .polRefines => .nativeDecisionAgreement'
)
delivery_literals=(
  'BridgeDelivery'
  'bridgeDelivery'
  'deliveryRecord_bridge'
)
v1_literals=(
  '7c1ac599060422c81d804f4bd503630e045fcba02ae1844c401590411817306b'
  '16ac36bed290e61c029407756f21688d00ea9cf7fcfba318aa90e9612a1067a3'
  '1200f77f75bbe1405d0276d094c4b11f0e374f62f4df5006f7b80f16d245d59c'
  '45 rows agree, 0 divergences'
)
v2_literals=(
  '69712c88bac30d37b48292d5bebaeffaade0c006ff809780b43216f1229e00b2'
  '7aa3cfa700177e32190c562ac5441052111b4e18d18c2b8a0d362fb2c194f9e9'
  '87e66e1'
  '1.003073'
  '1003073'
  '0.948489'
  '948489'
)
composition_literals=(
  'publicTargetAt_of_releasePremises'
  'ReleasePremises'
  'noncharBytes_pinnedWalk_aborted'
  'producedExecution_terminates'
  'produced_native_sound'
  'produced_native_refuses'
  'produced_native_complete'
  'nativeTapeRun'
  'ExternalAssumption.zigCompilerFidelity'
  'conditional per input'
  'NativeObjectImage'
    'WalkSound'
  'polRefines'
  'releasePremises_residual_holds_at_empty'
)
realization_literals=(
  'publicTarget_of_realization'
  'publicTargetAt_of_realization'
  'producedPremises_of_realization'
  'releasePremises_of_realization'
  'NativeObjectRealization'
)
termination_literals=(
  'pinnedWalk_terminates'
  'producedCall_returns'
  'CompilerProgressTransfer'
  'compiledCall_progress'
)
audit_literals=(
  'SourceWriteLink'
  'sourceWriteLink_realization'
)
composition_record_literals=(
  'Zigolean/ReleaseFast/Public/Composition.lean'
  '`ReleasePremises` has one field, `image`'
  'The all-input form is `publicTarget_of_realization : NativeObjectRealization → publicTarget`'
  '`producedPremises_polRefines`'
  'theorem `pinnedWalk_terminates`'
  '`producedCall_returns`'
  '`CompilerProgressTransfer` is a hypothesis with no Lean witness'
  '`PublicBoundary.notAborted` is over `stagedWalk`'
  '`publicTarget := ∀ bs, publicTargetAt bs`'
  '`walkAccepts`, `replay`, `utf8`, `term`, `prefilter` and `utf8Refuses` are discharged'
  '`SourceWriteLink` is not proved inhabited'
  'Bounded completeness'
  'path-materialized scratch manifest'
)
record_literals=(
  "${public_entry_literals[@]}"
  "${delivery_literals[@]}"
  "${v1_literals[@]}"
  "${v2_literals[@]}"
  "${composition_literals[@]}"
  "${realization_literals[@]}"
  "${termination_literals[@]}"
  "${audit_literals[@]}"
  "${composition_record_literals[@]}"
)
stale_claims=(
  'the all-input correctness claim is held: `publicTarget_of_executionFacts` is conditional on the nine universal `ExecutionFacts` hypotheses, and the universal `clean` and `prefilter` facts are refuted even with sufficient allocation by the lone quote and the quoted raw U+FDD0, so the conditional theorem is not usable as correctness'
  'The remaining work is the `image` writer/ABI trust row'
  'The public-entry release is not complete'
  'is stated, not proved'
  'the repository declares no `lean_exe`'
  'two `ReleasePremises` fields'
  '`polRefines` is the remaining mathematical residual'
)

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
seed="$work/seed"

for rel in "${files[@]}"; do
  mkdir -p "$seed/$(dirname "$rel")"
  cp "$root/$rel" "$seed/$rel"
done

cases=0
failures=0
fail_case() { printf 'release-record-contract: FAIL %s\n' "$*" >&2; failures=$((failures + 1)); }

check_status=0
check_out=
check_err=
run_checker() { # tree
  : >"$work/.out"
  : >"$work/.err"
  if ( cd "$1" && bash "$checker_rel" ) >"$work/.out" 2>"$work/.err"; then
    check_status=0
  else
    check_status=$?
  fi
  check_out=$(cat "$work/.out")
  check_err=$(cat "$work/.err")
}

last_out_line() { printf '%s\n' "$check_out" | tail -n 1; }

# Remove only the literal's exact text from every line that carries it.  The
# rest of each line is preserved, so literals co-located with the target stay
# available to the checker's other requirements.
remove_exact_text() { # file literal out
  local file=$1 lit=$2 out=$3 line
  : >"$out"
  while IFS= read -r line || [ -n "$line" ]; do
    printf '%s\n' "${line//"$lit"/}" >>"$out"
  done <"$file"
}

# Removing one literal's text from its owning file must fail, and the checker
# must name that same literal.  No other co-located literal satisfies the case.
run_removal_group() { # rel label literals-array-name
  local rel=$1 label=$2
  local -n literals=$3
  local lit tree
  for lit in "${literals[@]}"; do
    cases=$((cases + 1))
    tree="$work/case-$cases"
    cp -a "$seed" "$tree"
    remove_exact_text "$tree/$rel" "$lit" "$work/.mutated"
    mv "$work/.mutated" "$tree/$rel"
    if grep -F -q -- "$lit" "$tree/$rel"; then
      fail_case "$label: fixture still carries '$lit' after removing its text"
      continue
    fi
    run_checker "$tree"
    if [ "$check_status" -eq 0 ]; then
      fail_case "$label: '$rel' without '$lit' passed the check"
      continue
    fi
    if ! printf '%s\n' "$check_err" | grep -F -q -- "($lit)"; then
      fail_case "$label: '$rel' without '$lit': checker did not print the target literal in its message form: $check_err"
    fi
  done
}

# (a) The intact record passes its own check.
cases=$((cases + 1))
tree="$work/case-$cases"
cp -a "$seed" "$tree"
run_checker "$tree"
if [ "$check_status" -ne 0 ]; then
  fail_case "intact release record did not pass (exit $check_status): $check_err"
elif [ "$(last_out_line)" != 'release-record: ok' ]; then
  fail_case "intact release record did not end with 'release-record: ok' (stdout: $check_out)"
fi

# (b)-(f) Each owning file loses one required literal's exact text.
run_removal_group "$record_rel" "record" record_literals
run_removal_group "$public_entry_rel" "Public/Entry.lean" public_entry_literals
run_removal_group "$delivery_rel" "Public/Delivery.lean" delivery_literals
run_removal_group "$v2_rel" "Benchmark/RECORD-V2.md" v2_literals
run_removal_group "$public_record_rel" "Differential/PUBLIC-RECORD.md" v1_literals
run_removal_group "$composition_rel" "Public/Composition.lean" composition_literals
run_removal_group "$realization_wiring_rel" "Public/RealizationWiring.lean" realization_literals
run_removal_group "$walk_termination_rel" "Public/WalkTermination.lean" termination_literals
run_removal_group "$realization_audit_rel" "Public/RealizationAudit.lean" audit_literals

# (g) Restating a superseded status claim must fail, naming the phrase.
for phrase in "${stale_claims[@]}"; do
  cases=$((cases + 1))
  tree="$work/case-$cases"
  cp -a "$seed" "$tree"
  printf '\n%s\n' "$phrase" >>"$tree/$record_rel"
  run_checker "$tree"
  if [ "$check_status" -eq 0 ]; then
    fail_case "record restating stale claim '$phrase' passed the check"
  elif ! printf '%s\n' "$check_err" | grep -F -q -- "stale claim: $phrase"; then
    fail_case "record restating '$phrase': checker did not print 'stale claim: $phrase': $check_err"
  fi
done

if [ "$failures" -ne 0 ]; then
  printf 'release-record-contract: %d of %d cases failed\n' "$failures" "$cases" >&2
  exit 1
fi

printf 'release-record-contract: ok\n'
