#!/usr/bin/env bash
# Consistency check for the ReleaseFast release record.
#
# Every listed literal must occur verbatim in the release record and in the
# declaration or record that owns it.  The R1 recorded build hashes must occur
# on exactly one line each, and that line must name R1 and state the
# non-identification.  Only literal (grep -F) matching is used: a missing or
# mislabelled literal is a failure.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)
record="$root/Zigolean/ReleaseFast/Release/RELEASE.md"
pin="$root/Zigolean/ReleaseFast/Pin/Entry.lean"
r7="$root/Zigolean/ReleaseFast/Benchmark/RECORD.md"
r6="$root/Zigolean/ReleaseFast/Differential/RECORD.md"
policyRefusal="$root/Zigolean/ReleaseFast/Policy/Refusal.lean"
policyAdapter="$root/Zigolean/ReleaseFast/Policy/Adapter.lean"
register="$root/Zigolean/ReleaseFast/Boundary/Register.lean"
publicEntry="$root/Zigolean/ReleaseFast/Public/Entry.lean"
delivery="$root/Zigolean/ReleaseFast/Public/Delivery.lean"
v2="$root/Zigolean/ReleaseFast/Benchmark/RECORD-V2.md"
publicRecord="$root/Zigolean/ReleaseFast/Differential/PUBLIC-RECORD.md"
composition="$root/Zigolean/ReleaseFast/Public/Composition.lean"
realizationWiring="$root/Zigolean/ReleaseFast/Public/RealizationWiring.lean"
walkTermination="$root/Zigolean/ReleaseFast/Public/WalkTermination.lean"
realizationAudit="$root/Zigolean/ReleaseFast/Public/RealizationAudit.lean"

status=0
fail() { printf 'release-record: %s\n' "$*" >&2; status=1; }

require() { # file literal label
  if ! grep -F -q -- "$2" "$1"; then
    fail "missing in ${1#"$root"/}: $3 ($2)"
  fi
}

line_count() { # file literal
  grep -F -c -- "$2" "$1" || true
}

for f in "$record" "$pin" "$r7" "$r6" "$policyRefusal" "$policyAdapter" "$register" \
         "$publicEntry" "$delivery" "$v2" "$publicRecord" "$composition" \
         "$realizationWiring" "$walkTermination" "$realizationAudit"; do
  if [ ! -f "$f" ]; then
    fail "not a file: ${f#"$root"/}"
  fi
done
if [ "$status" -ne 0 ]; then
  exit 1
fi

# The 12 SourcePin String fields, as literals in Pin/Entry.lean and the record.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "source identity"
  require "$pin" "$lit" "source identity"
done <<'LITERALS'
https://github.com/scidonia/lean-llvm
dag/json-perf
89250da2e85080b0c4aaa4a8da87fc96863eea6c
dcfcb07491d200cde9179b59e044a0f49a3db722
586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845
0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5
e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016
409ce2b2ee0e351ca2ab01b30260ac8899cb93bbc6e9d439b6ddf7e73f0705a5
8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394
1f0bdf118300ba283e6398102b2f9955646f9b76a6cdc239dae012ce1d19f5ba
64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc
2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19
LITERALS

# The R7 built-identity literals, in Benchmark/RECORD.md and the record.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "R7 built identity"
  require "$r7" "$lit" "R7 built identity"
done <<'LITERALS'
7305e5664bb28410a226b52ecded7cf4f371592278d6e0906bb3e5e468a8c9fd
9a9f96f5438fb939083193276bd4d58201f9d707e42e280bae2ac101f94a8525
dfa626bc1bb7789d4fa6f933a592e60c2d6f9708fe08c915f1c102e15bb2dc78
f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0
0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5
f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620
835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966
fd2c05307241b7a01cae67f02f9f031c29d424ea90f95beded6e5265966ed368
db2aa8be4b9fb461dfcd35aed84c645ef919268275363ed4e6b671c58851b11f
951cb0fa7fa508c2f497614a1f6435affcb4513c65cf4d89b96b34653eee831d
08c02b3c1b0449638f49898630c4d487acc645ccd35091d7258252ab1d8cb302
890bda80e88f40e3b916591b31191e68978c7be3f804360042b406668163c3a2
1ebe601d1344a95a88c7f84eaca04836c41bb8fd6d81f0723490b9c3f1236031
LITERALS

# The current recorded-run identity, in Differential/RECORD.md and the record.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "current differential identity"
  require "$r6" "$lit" "current differential identity"
done <<'LITERALS'
b1b3a7af79feb6353a5dc49d828d7d49401d3537ee1e0d37c8377096c7dbbeea
93979460fa89e1326c77fce78ad3b74408e8fbaee5b17797a95f75b42f2014c2
9e97b737de7ba69fadc2d807a408a8d2ccde55230835feec6477da0529b67cb0
4ec009241a71263443285373e49bb57f4c67e214efff35b13cf5973bcaa01aa3
b1189b757251029d33e867dabbd931497194a21ac5ca2228b73dda572fb28eac
495373c79a8db7334ee058b0201ce1c4fc8e247082af7acce9c8029e8a9ef083
b77165a30d49962d20b422de843d93b4945959d9896bfa200f8d114ac00f5b7f
LITERALS

# The superseded R6 run, kept only as labelled history in the record: the
# heading and the old identity literals.  Differential/RECORD.md no longer
# pins it, so this block must not require it there.
require "$record" "### Historical R6 run (superseded)" "historical R6 heading"
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "historical R6 run"
done <<'LITERALS'
b7ca6eca9ce2ca73f00dfa268a2573d2d6975c52f3557b267b792cc7bee1b030
96455864e3bd981cac94fb5d7212b0412c966f2fef362449bb54cdde8b31c293
720106de0a6908594cbc75083a2fb3e8282c90f8a806c92b595d3796ed3366a2
2ba8f8aaa8217c2ef1b64919b148bd2842c34a479bdf4a057863a77fe5dcd281
9e508e40b269eb20a2d1691b54bb8a8a753bfaf9120a9b5dc40c3903a750da43
9de30ad6513182280676eee528c5befdfe8d6290f5cb066ac7a14e98d30221fb
d7dde3eb
LITERALS

# The policy declarations the record cites exist in their owning modules.
require "$policyRefusal" "policyBodyFull_of_noncharacter" "policy lemma (Policy/Refusal.lean)"
require "$policyRefusal" "policyBodyFull_of_invalid" "policy validation precedence (Policy/Refusal.lean)"
require "$policyRefusal" "policyBodyFull_of_clean" "policy inertness (Policy/Refusal.lean)"
require "$policyAdapter" "adapterOut_policyBodyFull" "policy exposure (Policy/Adapter.lean)"
require "$register" "inductive TrustedRow" "assumption register (Boundary/Register.lean)"
require "$register" "walkBodyStepWiring" "walk body-step wiring (Boundary/Register.lean)"

# The public-entry target, its nine bridge rows and the completeness/naming/
# pinning theorems, in the record and in the declaring module.  A row is the
# exact field-to-assumption pair, so a changed pairing fails on either side.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "public entry"
  require "$publicEntry" "$lit" "public entry (Public/Entry.lean)"
done <<'LITERALS'
NativeEntryBridge
nativeEntryContracts_of_bridge
publicTarget_of_bridge
bridgeFields_complete
bridgeFields_named
bridgeFields_pinned
bridgeFields.length = 9
| .overLimit => .abiObjectLayout
| .run => .abiObjectLayout
| .premises => .externContracts
| .statusModel => .nativeDecisionAgreement
| .statusEarly => .abiObjectLayout
| .noAlloc => .abiObjectLayout
| .utf8RefusalReplay => .adapterRefusalReplay
| .layout => .abiObjectLayout
| .polRefines => .nativeDecisionAgreement
LITERALS

# The delivery bundle that carries the target, in the record and in
# Public/Delivery.lean.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "public entry delivery"
  require "$delivery" "$lit" "public entry delivery (Public/Delivery.lean)"
done <<'LITERALS'
BridgeDelivery
bridgeDelivery
deliveryRecord_bridge
LITERALS

# The V1 public-entry differential identity, in Differential/PUBLIC-RECORD.md
# and the record.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "V1 public-entry differential"
  require "$publicRecord" "$lit" "V1 public-entry differential (PUBLIC-RECORD.md)"
done <<'LITERALS'
7c1ac599060422c81d804f4bd503630e045fcba02ae1844c401590411817306b
16ac36bed290e61c029407756f21688d00ea9cf7fcfba318aa90e9612a1067a3
1200f77f75bbe1405d0276d094c4b11f0e374f62f4df5006f7b80f16d245d59c
45 rows agree, 0 divergences
LITERALS

# The V2 measured executable identity and timing provenance, in
# Benchmark/RECORD-V2.md and the record.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "V2 measured identity"
  require "$v2" "$lit" "V2 measured identity (RECORD-V2.md)"
done <<'LITERALS'
69712c88bac30d37b48292d5bebaeffaade0c006ff809780b43216f1229e00b2
7aa3cfa700177e32190c562ac5441052111b4e18d18c2b8a0d362fb2c194f9e9
87e66e1
1.003073
1003073
0.948489
948489
LITERALS

# The per-input composition theorem, in the record and in Composition.lean.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "per-input composition"
  require "$composition" "$lit" "per-input composition (Public/Composition.lean)"
done <<'LITERALS'
publicTargetAt_of_releasePremises
ReleasePremises
noncharBytes_pinnedWalk_aborted
producedExecution_terminates
produced_native_sound
produced_native_refuses
produced_native_complete
nativeTapeRun
ExternalAssumption.zigCompilerFidelity
conditional per input
NativeObjectImage
WalkSound
polRefines
releasePremises_residual_holds_at_empty
LITERALS

# The all-input realization theorem, in the record and in
# RealizationWiring.lean.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "all-input realization"
  require "$realizationWiring" "$lit" "all-input realization (Public/RealizationWiring.lean)"
done <<'LITERALS'
publicTarget_of_realization
publicTargetAt_of_realization
producedPremises_of_realization
releasePremises_of_realization
NativeObjectRealization
LITERALS

# The source-walk termination and compiler-progress trust rows, in the record
# and in WalkTermination.lean.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "walk termination trust"
  require "$walkTermination" "$lit" "walk termination trust (Public/WalkTermination.lean)"
done <<'LITERALS'
pinnedWalk_terminates
producedCall_returns
CompilerProgressTransfer
compiledCall_progress
LITERALS

# The realization audit's source-write link, in the record and in
# RealizationAudit.lean.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "realization audit"
  require "$realizationAudit" "$lit" "realization audit (Public/RealizationAudit.lean)"
done <<'LITERALS'
SourceWriteLink
sourceWriteLink_realization
LITERALS

# Record-only composition and run-state literals.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "per-input composition record"
done <<'LITERALS'
Zigolean/ReleaseFast/Public/Composition.lean
`ReleasePremises` has one field, `image`
The all-input form is `publicTarget_of_realization : NativeObjectRealization → publicTarget`
`producedPremises_polRefines`
theorem `pinnedWalk_terminates`
`producedCall_returns`
`CompilerProgressTransfer` is a hypothesis with no Lean witness
`PublicBoundary.notAborted` is over `stagedWalk`
`publicTarget := ∀ bs, publicTargetAt bs`
`walkAccepts`, `replay`, `utf8`, `term`, `prefilter` and `utf8Refuses` are discharged
`SourceWriteLink` is not proved inhabited
Bounded completeness
path-materialized scratch manifest
LITERALS

# The superseded status claims must not return to the record.
for stale in \
  "the all-input correctness claim is held: \`publicTarget_of_executionFacts\` is conditional on the nine universal \`ExecutionFacts\` hypotheses, and the universal \`clean\` and \`prefilter\` facts are refuted even with sufficient allocation by the lone quote and the quoted raw U+FDD0, so the conditional theorem is not usable as correctness" \
  "The remaining work is the \`image\` writer/ABI trust row" \
  "AdapterReplay" \
  "noncharBytes_not_releasePremises" \
  "No walk-level public refusal is claimed" \
  "The public-entry release is not complete" \
  "is stated, not proved" \
  'the repository declares no `lean_exe`' \
  'two `ReleasePremises` fields' \
  '`polRefines` is the remaining mathematical residual'; do
  if grep -F -q -- "$stale" "$record"; then
    fail "stale claim: $stale"
  fi
done

# The differential's recorded summary line, in both records.
while IFS= read -r lit; do
  [ -n "$lit" ] || continue
  require "$record" "$lit" "differential agreement"
  require "$r6" "$lit" "differential agreement"
done <<'LITERALS'
compare: 38 agree, 0 divergences pinned, 4 stage-only
LITERALS

# R1's recorded build hashes: one line each, naming R1 and the non-identification.
check_r1_line() { # literal label
  local lit=$1 label=$2 n line
  n=$(line_count "$record" "$lit")
  if [ "$n" -ne 1 ]; then
    fail "$label must occur on exactly one line, found $n ($lit)"
    return
  fi
  line=$(grep -F -m 1 -- "$lit" "$record")
  case "$line" in
    *R1*) ;;
    *) fail "$label line does not name R1 ($lit)" ;;
  esac
  case "$line" in
    *"not identified with"*) ;;
    *) fail "$label line does not state the non-identification ($lit)" ;;
  esac
}

check_r1_line 7e10abcf7ed6a56ca6b397ed061f0a5dc3c03e9c09240dcb3ea8cbfa71a203e8 "R1 recorded walk object"
check_r1_line eb32c62dee2b37df64ac045d16d96124b648a3c324ba87b9d6fb7e4e6deecf89 "R1 recorded archive"

# The R7 fast walk object is named as R7 on at least one line.
if ! grep -F -- f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0 "$record" \
    | grep -F -q R7; then
  fail "the R7 fast walk object is not named as R7 in RELEASE.md"
fi

if [ "$status" -ne 0 ]; then
  exit 1
fi
printf 'release-record: ok\n'
