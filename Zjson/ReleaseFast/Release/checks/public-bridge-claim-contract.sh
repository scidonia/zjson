#!/usr/bin/env bash
# Behavior contract for the public-entry bridge claim check.
#
# A maintainer runs `bash Zigolean/ReleaseFast/Release/checks/public-bridge-claim.sh`
# at the repository root.  This scenario copies the real checker and the five
# release documents into a temporary tree, then checks the two-sided binding:
# the intact documents pass; removing one required literal from one document
# fails and names that literal; injecting one forbidden phrase into one
# document fails and names that phrase.  The matrix is:
#   1 intact case;
#   4 x 35 = 140 release-literal removals;
#   1 x 41 = 41 handoff-literal removals;
#   5 x 36 = 180 forbidden-phrase injections;
#   362 cases in total.
#
# Only bash, coreutils and grep are used; the checker is invoked as a process
# and never an internal function.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)

checker_rel="Zigolean/ReleaseFast/Release/checks/public-bridge-claim.sh"

release_docs=(
  "Zigolean/ReleaseFast/Release/RELEASE.md"
  "docs/planning/ROADMAP.md"
  "docs/planning/zigolean-current-handoff.md"
)

required_release=(
  'publicTarget_of_realization : NativeObjectRealization → publicTarget'
  '`publicTarget := ∀ bs, publicTargetAt bs`'
  'Zigolean/ReleaseFast/Public/RealizationWiring.lean'
  'Zigolean/ReleaseFast/Public/Composition.lean'
  'publicTargetAt_of_releasePremises'
  '`ReleasePremises` has one field, `image`'
  'NativeObjectImage'
  '`producedPremises_polRefines`'
  'WalkSound'
  'polRefines'
  '`walkAccepts`, `replay`, `utf8`, `term`, `prefilter` and `utf8Refuses` are discharged'
  'produced_native_sound'
  'produced_native_refuses'
  'produced_native_complete'
  'ValidDocument'
  '`16 + 8 * count`'
  'Bounded completeness'
  'default input, depth and token limits'
  'theorem `pinnedWalk_terminates`'
  '`producedCall_returns`'
  'producedExecution_terminates'
  '`PublicBoundary.notAborted` is over `stagedWalk`'
  'compiled-entry termination is the `ExternalAssumption.zigCompilerFidelity` trust row, not a theorem'
  '`CompilerProgressTransfer` is a hypothesis with no Lean witness'
  '`nativeTapeRun` is opaque'
  '`SourceWriteLink` is not proved inhabited'
  'noUniversalExecutionFacts'
  'noUniversalCleanEvenWithAllocation'
  'noUniversalPrefilterEvenWithAllocation'
  'noNativeEntryBridge'
  '`NativeEntryBridge` is uninhabited'
  'publicTarget_of_bridge'
  'benchmark and the executable differential are unaffected'
  'North Star is termination, soundness and bounded completeness'
  'noncharBytes_pinnedWalk_aborted'
)

handoff_doc="docs/planning/zigolean-json-proof-handoff-cd76e29.md"

required_handoff=(
  "${required_release[@]}"
  '## North Star'
  'terminates and implements the existing JSON model'
  '**Soundness.**'
  '**Bounded completeness.**'
  '**Policy/string refinement.**'
  '**Trust rows.**'
)

forbidden=(
  'the all-input correctness claim is held: `publicTarget_of_executionFacts` is conditional on the nine universal `ExecutionFacts` hypotheses, and the universal `clean` and `prefilter` facts are refuted even with sufficient allocation by the lone quote and the quoted raw U+FDD0, so the conditional theorem is not usable as correctness'
  'The remaining work is the `image` writer/ABI trust row'
  'AdapterReplay'
  'noncharBytes_not_releasePremises'
  'No walk-level public refusal is claimed'
  'no walk-level public refusal is claimed'
  'proved conditional on the nine universal per-execution'
  'no unconditional correctness is claimed'
  'active plan is the native-entry repair handoff'
  'follows unconditionally'
  'proved correct on all inputs'
  'publicTarget is proved'
  'bridge is inhabited'
  'otherwise inhabit'
  'the three next obligations are the execution relation, the branch distinctions, and the status and output derivation'
  'the three next obligations are the prefilter skip soundness, the string-scan branch, and the status and output derivation'
  'all-input theorem is proved'
  'all-input `publicTarget` theorem'
  'unconditional correctness'
  'termination of the compiled entry is proved'
  'compiled-entry termination is proved'
  'public termination is proved'
  '`publicTarget` is unconditional'
  'five `ReleasePremises` fields'
  'five-field `ReleasePremises`'
  '`term` is false at the lone quote'
  'loneQuote_not_releasePremises'
  'all-input branch derivation'
  'UTF-8 refusal alignment'
  'unconditionally correct'
  'the compiled entry terminates'
  'compiled termination is proved'
  'all-input correctness is proved'
  'the public entry terminates on every input'
  'two `ReleasePremises` fields'
  '`polRefines` is the remaining mathematical residual'
)

docs=(
  "${release_docs[@]}"
  "$handoff_doc"
)

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
seed="$work/seed"

mkdir -p "$seed/$(dirname "$checker_rel")"
cp "$root/$checker_rel" "$seed/$checker_rel"
for rel in "${docs[@]}"; do
  mkdir -p "$seed/$(dirname "$rel")"
  cp "$root/$rel" "$seed/$rel"
done

cases=0
failures=0
fail_case() { printf 'public-bridge-claim-contract: FAIL %s\n' "$*" >&2; failures=$((failures + 1)); }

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

last_out_line() { tail -n 1 "$work/.out"; }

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

# A removal case must fail and the checker must name the document and literal.
removal_case() { # rel literal
  local rel=$1 lit=$2 tree
  cases=$((cases + 1))
  tree="$work/case-$cases"
  cp -a "$seed" "$tree"
  remove_exact_text "$tree/$rel" "$lit" "$work/.mutated"
  mv "$work/.mutated" "$tree/$rel"
  run_checker "$tree"
  if [ "$check_status" -eq 0 ]; then
    fail_case "$rel without '$lit' passed the check"
    return
  fi
  if ! grep -F -q -- "missing in $rel: $lit" "$work/.err"; then
    fail_case "$rel without '$lit': checker did not name it: $check_err"
  fi
}

# An injection case must fail and the checker must name the document and phrase.
injection_case() { # rel phrase
  local rel=$1 phrase=$2 tree
  cases=$((cases + 1))
  tree="$work/case-$cases"
  cp -a "$seed" "$tree"
  printf '\n%s\n' "$phrase" >>"$tree/$rel"
  run_checker "$tree"
  if [ "$check_status" -eq 0 ]; then
    fail_case "$rel with forbidden phrase '$phrase' passed the check"
    return
  fi
  if ! grep -F -q -- "forbidden in $rel: $phrase" "$work/.err"; then
    fail_case "$rel with '$phrase': checker did not name it: $check_err"
  fi
}

# (a) The intact documents pass their own check.
cases=$((cases + 1))
tree="$work/case-$cases"
cp -a "$seed" "$tree"
run_checker "$tree"
if [ "$check_status" -ne 0 ]; then
  fail_case "intact documents did not pass (exit $check_status): $check_err"
elif [ "$(last_out_line)" != 'public-bridge-claim: ok' ]; then
  fail_case "intact documents did not end with 'public-bridge-claim: ok' (stdout: $check_out)"
fi

# (b) Removing one release literal from one release document must fail.
for rel in "${release_docs[@]}"; do
  for lit in "${required_release[@]}"; do
    removal_case "$rel" "$lit"
  done
done

# (c) Removing one handoff literal from the handoff must fail.
for lit in "${required_handoff[@]}"; do
  removal_case "$handoff_doc" "$lit"
done

# (d) Injecting one forbidden phrase into one document must fail.
for rel in "${docs[@]}"; do
  for phrase in "${forbidden[@]}"; do
    injection_case "$rel" "$phrase"
  done
done

if [ "$failures" -ne 0 ]; then
  printf 'public-bridge-claim-contract: %d of %d cases failed\n' "$failures" "$cases" >&2
  exit 1
fi

printf 'public-bridge-claim-contract: %d/%d cases ok\n' "$cases" "$cases"
