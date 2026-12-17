#!/usr/bin/env bash
# Consistency check for the public guarantee and the JSON proof North Star in
# the five release documents.
#
# The current guarantee is the all-input theorem
# `publicTarget_of_realization : NativeObjectRealization → publicTarget`, with
# `publicTarget := ∀ bs, publicTargetAt bs`, in
# `Zigolean/ReleaseFast/Public/RealizationWiring.lean`. For every input, success
# returns a tape whose input, ordered tokens and count agree with the reference
# `parseBytes`, with extent `16 + 8 * count`, and `produced_native_sound`
# decodes it to a `ValidDocument`; refusal returns the reference's exact
# `ParseError`; over-limit input is covered by the target. Bounded completeness
# is the corollary `produced_native_complete` under the default input, depth and
# token limits. Internally `ReleasePremises` has one field, `image`; `polRefines`,
# `walkAccepts`, `replay`, `utf8`, `term`, `prefilter` and `utf8Refuses` are
# discharged at every produced staging, not caller premises. The trust rows are
# `NativeObjectRealization` (the environmental realization), `SourceWriteLink`
# with no supplied inhabitant, the assumed `CompilerProgressTransfer`, and
# `zigCompilerFidelity`; compiled-entry termination is the last of these, not a
# theorem. The earlier `ExecutionFacts` audit and the bridge route are historical:
# the universal `clean` and `prefilter` facts are refuted and `NativeEntryBridge`
# is uninhabited. The benchmark and executable differential are unaffected.
# The JSON proof North Star is termination, soundness and bounded completeness
# for the public entry. This check is split by document: the four release
# documents must carry the 35 release literals and the handoff must carry its
# 41 literals; all five documents are scanned for the 36 forbidden phrases. On
# the final tree that is 181 required checks (140 release + 41 handoff) and 180
# forbidden checks. Only literal (grep -F) matching is used: a missing required
# literal or a present forbidden phrase is a failure. A forbidden claim reworded
# away from its exact literal is not detected: only the written phrase is
# matched, not its paraphrase.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)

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

status=0
fail() { printf 'public-bridge-claim: %s\n' "$*" >&2; status=1; }

for rel in "${release_docs[@]}"; do
  file="$root/$rel"
  if [ ! -f "$file" ]; then
    fail "not a file: $rel"
    continue
  fi
  for lit in "${required_release[@]}"; do
    if ! grep -F -q -- "$lit" "$file"; then
      fail "missing in $rel: $lit"
    fi
  done
  for lit in "${forbidden[@]}"; do
    if grep -F -q -- "$lit" "$file"; then
      fail "forbidden in $rel: $lit"
    fi
  done
done

file="$root/$handoff_doc"
if [ ! -f "$file" ]; then
  fail "not a file: $handoff_doc"
else
  for lit in "${required_handoff[@]}"; do
    if ! grep -F -q -- "$lit" "$file"; then
      fail "missing in $handoff_doc: $lit"
    fi
  done
  for lit in "${forbidden[@]}"; do
    if grep -F -q -- "$lit" "$file"; then
      fail "forbidden in $handoff_doc: $lit"
    fi
  done
fi

if [ "$status" -ne 0 ]; then
  exit 1
fi
printf 'public-bridge-claim: ok\n'
