#!/usr/bin/env bash
# Verify the V2 end-to-end measurement record against the repository.
#
#   bash Zjson/ReleaseFast/Benchmark/checks/verify-e2e.sh
#   bash Zjson/ReleaseFast/Benchmark/checks/verify-e2e.sh --controls
#
# This check needs the repository only: no pinned tree, no Zig, no Lean, no
# network and no capture.  It checks the frozen identity and declarations,
# the 28 equality rows, the process and in-process row sets, re-derives
# `summary.tsv` with `e2e-analyze.awk`, compares the two per-document ppm lists
# in `Public/Bench.lean` with that summary, and refuses each named mutation of
# `expected-v2/` with a named diagnostic.
#
# It cannot recompute the observation-row hashes, the nanosecond values, the
# built object hashes, the C-route executable, or the `#print axioms` output
# from prose; the untracked capture bundle and the worker build log are the
# evidence for those layers.  It cannot decide that a ratio was physically
# measured, only that the recorded rows derive it.
#
# In the zjson checkout the V2 source-identity inputs were recorded in the
# historical zigolean tree:
#   - `expected-v2/sources.sha256` names Zigolean/ReleaseFast/... paths.  This
#     check maps them to Zjson/ReleaseFast/... and verifies every producer file
#     still present.  `e2e-launch.c` is absent and the recorded hash of
#     `verify-e2e.sh` is the historical zigolean checker, so those two rows are
#     reported as explicit blockers rather than silently skipped.
#   - `source-verification/SHA256SUMS` is absent, so its recorded hash is
#     reported as an explicit blocker.
#   - the frozen-path git list covers the surviving Zjson paths; the removed
#     `perf/`, `source-verification/` and `docs/planning/ROADMAP.md` paths are
#     absent from this checkout.
#
# Exit: 0 every check passed; 1 one or more checks or controls failed.
#
# Internal options, used by the control matrix and not part of the advertised
# route: `--expected DIR` checks another directory, `--controls` runs the
# checks and then the mutation matrix with the summary line suppressed.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
bench=$(cd "$here/.." && pwd)
repo=$(cd "$bench/../../.." && pwd)
exp=$bench/expected-v2
record=$bench/RECORD-V2.md
module=$repo/Zjson/ReleaseFast/Public/Bench.lean
hist=$bench/expected/historical.tsv
analyzer=$bench/e2e-analyze.awk
manifest=$bench/expected/manifest.tsv
refusals=$bench/expected/refusals.tsv
self=$here/$(basename "$0")

EXE_SHA=69712c88bac30d37b48292d5bebaeffaade0c006ff809780b43216f1229e00b2
ZIG_ARCHIVE_SHA=7aa3cfa700177e32190c562ac5441052111b4e18d18c2b8a0d362fb2c194f9e9
V1_EXE_SHA=7c1ac599060422c81d804f4bd503630e045fcba02ae1844c401590411817306b
V1_ZIG_ARCHIVE_SHA=16ac36bed290e61c029407756f21688d00ea9cf7fcfba318aa90e9612a1067a3
WALK_FAST_SHA=4369c7530fe58a09e808b4a2ba6c269008f82b42a6aef797c43b8d48b72710bc
V1_WALK_FAST_SHA=3c94654505f97955a9a7869539e804e3e12459bf24c1ff14a638f4d4add4ea76
EXACT_REBUILD_EXE_SHA=c6581a597ad94111562622e80666bb2611d533e78bafd88885f13bde1b9bfd16
BASE_ARCHIVE_SHA=7f4fb026e12d56f3f6b59eceace8e02154ae53016472ddbaf1c2cfaf84f1ae09
RESPONSE_SHA=db09b1df9ed13648bb8018cb091c2308dc5c96223641153eeb577b3b8942402f
RESPONSE_LINES=39
DRIVER_SHA=5b19d65cf2df221b6c1f1874064e7fa6ba71f49ad8f3c09fe2051ba9f3a63b4d
HOST_DIGEST=08c02b3c1b0449638f49898630c4d487acc645ccd35091d7258252ab1d8cb302
TREE_ARCHIVE_SHA=64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc
SHA256SUMS_SHA=2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19
MANIFEST_SHA=890bda80e88f40e3b916591b31191e68978c7be3f804360042b406668163c3a2
REFUSALS_SHA=1ebe601d1344a95a88c7f84eaca04836c41bb8fd6d81f0723490b9c3f1236031
DIFF_OBS_SHA=1200f77f75bbe1405d0276d094c4b11f0e374f62f4df5006f7b80f16d245d59c
WORKER=v2-public-entry-benchmark-rebuild-01a23129
ZONE=asia-south1-a

controls_only=0
expected_override=0
while [ "$#" -gt 0 ]; do
    case $1 in
        --expected)
            [ "$#" -ge 2 ] || { printf 'verify-e2e: --expected needs a directory\n' >&2; exit 2; }
            exp=$2
            expected_override=1
            shift
            ;;
        --controls) controls_only=1 ;;
        -h|--help)
            printf 'usage: verify-e2e.sh [--controls] [--expected DIR]\n' >&2
            exit 0
            ;;
        *) printf 'verify-e2e: unknown argument %s\n' "$1" >&2; exit 2 ;;
    esac
    shift
done

# A control copy may carry its own record, module and frozen historical table;
# the normal run reads the repository's.
if [ -f "$exp/RECORD-V2.md" ]; then record=$exp/RECORD-V2.md; fi
if [ -f "$exp/Bench.lean" ]; then module=$exp/Bench.lean; fi
if [ -f "$exp/historical.tsv" ]; then hist=$exp/historical.tsv; fi

fails=0
fail() {
    printf 'verify-e2e: %s\n' "$*" >&2
    fails=$((fails + 1))
}
meta() { awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$exp/metadata.txt"; }
ident() { awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$exp/identity.txt"; }
pre() { awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$exp/pre-run.txt"; }
is64() { printf '%s' "$1" | grep -Eq '^[0-9a-f]{64}$'; }
block() {
    awk -v m="$1" '
        $1 == "MODE" { on = ($2 == m); if (on) print; next }
        on { print }
    ' "$exp/summary.tsv"
}

# --- 1. required files -----------------------------------------------------

required=(
    metadata.txt identity.txt gates.txt cases.tsv pre-run.txt post-run.txt quiescence.txt
    equality.tsv timings-process.tsv timings-inproc-zig.tsv summary.tsv
    axioms.txt sources.sha256 raw-bundle.sha256
    differential/metadata.txt differential/public.obs differential/compare.txt
    differential/controls-run.txt differential/observations.sha256
    differential/run.txt differential/manifest.sha256
)
missing=0
for f in "${required[@]}"; do
    if [ ! -f "$exp/$f" ]; then
        fail "missing expected-v2/$f"
        missing=1
    fi
done
if [ "$missing" = 1 ]; then
    printf 'verify-e2e: %d failure(s)\n' "$fails" >&2
    exit 1
fi

# --- 2. the frozen declarations and their stamps ---------------------------

grep -q 'threshold_ppm=1100000' "$exp/gates.txt" ||
    fail "gates.txt lacks the threshold literal 1100000"
grep -qx 'walk.gate rule=r7-walk-gate numerator=walk-zig denominator=walk-flat threshold_ppm=1100000 applies=corpus-median exceptions=named-and-permitted' \
    "$exp/gates.txt" ||
    fail "gates.txt walk gate is not the R7 1,100,000 ppm declaration"
grep -qx 'e2e.gate numerator=release-executable denominator=croute-executable threshold_ppm=1100000 applies=per-document-and-corpus-median' \
    "$exp/gates.txt" ||
    fail "gates.txt end-to-end gate is not the 1,100,000 ppm all-rows declaration"
grep -qx 'declared.before capture' "$exp/gates.txt" ||
    fail "gates.txt does not declare the gates before capture"
grep -q 'corpus.valid=10 corpus.refusals=18' "$exp/gates.txt" ||
    fail "gates.txt does not declare the 10+18 corpus"
grep -qx 'identity.binding measured=build-once build=differential=pre-timing=post-timing hash=recorded-not-predicted' "$exp/gates.txt" ||
    fail "gates.txt does not declare the build-once identity binding"
grep -qx 'quiescence.pre load1_max=1.00 builds=none' "$exp/gates.txt" ||
    fail "gates.txt does not declare the pre-run quiescence rule"
grep -qx 'quiescence.per-round steal_ticks=0 running_max=2 load1=recorded sample=single-awk' "$exp/gates.txt" ||
    fail "gates.txt does not declare the per-round quiescence rule"
cmp -s "$exp/gates.txt" "$bench/e2e-gates.txt" ||
    fail "gates.txt is not byte-identical to the tracked declaration"
cmp -s "$exp/cases.tsv" "$bench/e2e-cases.tsv" ||
    fail "cases.tsv is not byte-identical to the tracked case table"
gates_sha=$(sha256sum "$bench/e2e-gates.txt" | cut -d' ' -f1)
cases_sha=$(sha256sum "$bench/e2e-cases.tsv" | cut -d' ' -f1)
[ "$(meta gates.sha256)" = "$gates_sha" ] ||
    fail "metadata gates.sha256 does not hash the tracked declaration"
[ "$(meta cases.sha256)" = "$cases_sha" ] ||
    fail "metadata cases.sha256 does not hash the tracked case table"
[ "$(pre gates.sha256)" = "$gates_sha" ] ||
    fail "pre-run gates.sha256 does not hash the tracked declaration"
[ "$(pre cases.sha256)" = "$cases_sha" ] ||
    fail "pre-run cases.sha256 does not hash the tracked case table"
[ "$(pre ordering)" = "gates-and-cases-stamped-before-first-timed-launch" ] ||
    fail "pre-run.txt lacks the ordering statement"
# The captured pre-run carries the ordering and gates/cases hashes. The
# executable/archive hashes and the identity binding are carried by
# metadata.txt, identity.txt and post-run.txt below; a pre-run that also
# carries them is checked for agreement, but their absence there is the
# recorded shape, not a finding.
if [ -n "$(pre executable.sha256)" ]; then
    [ "$(pre executable.sha256)" = "$EXE_SHA" ] ||
        fail "pre-run executable.sha256 disagrees with the measured identity"
fi
if [ -n "$(pre archive.zig.sha256)" ]; then
    [ "$(pre archive.zig.sha256)" = "$ZIG_ARCHIVE_SHA" ] ||
        fail "pre-run archive.zig.sha256 disagrees with the measured archive"
fi
if [ -n "$(pre identity.binding)" ]; then
    [ "$(pre identity.binding)" = "build-once-differential-pre-timing-post-timing" ] ||
        fail "pre-run identity.binding disagrees with the declaration"
fi
[ "$(awk 'NR > 1 && NF { n++ } END { print n + 0 }' "$exp/cases.tsv")" = 28 ] ||
    fail "cases.tsv does not carry 28 rows"

# --- 3. producer sources ---------------------------------------------------

listed=$(awk 'NF == 2 { print $2 }' "$exp/sources.sha256" | LC_ALL=C sort | paste -sd, -)
[ "$listed" = "Zigolean/ReleaseFast/Benchmark/checks/verify-e2e.sh,Zigolean/ReleaseFast/Benchmark/e2e-analyze.awk,Zigolean/ReleaseFast/Benchmark/e2e-cases.tsv,Zigolean/ReleaseFast/Benchmark/e2e-gates.txt,Zigolean/ReleaseFast/Benchmark/e2e-launch.c,Zigolean/ReleaseFast/Benchmark/e2e-run.sh" ] ||
    fail "sources.sha256 does not name exactly the six recorded producer paths"
while read -r want rel; do
    [ -n "${want:-}" ] || continue
    case $rel in
        Zigolean/ReleaseFast/*) mapped="Zjson/ReleaseFast/${rel#Zigolean/ReleaseFast/}" ;;
        *) mapped=$rel ;;
    esac
    if [ ! -f "$repo/$mapped" ]; then
        fail "sources.sha256: blocked: historical source $rel (mapped to $mapped) is absent from the zjson checkout; recorded sha256 $want cannot be verified"
        continue
    fi
    got=$(sha256sum "$repo/$mapped" | cut -d' ' -f1)
    if [ "$got" != "$want" ]; then
        fail "sources.sha256: blocked: historical source $rel (mapped to $mapped) bytes differ from the recorded V2 sha256 $want (got $got); the path-repaired zjson checker is not the historical zigolean producer"
    fi
done < "$exp/sources.sha256"

# --- 4. identity -----------------------------------------------------------

[ "$(meta base.revision)" = "87e66e1" ] ||
    fail "metadata base.revision is not 87e66e1"
[ "$(meta host.worker)" = "$WORKER" ] ||
    fail "metadata host.worker is not the replacement instance"
[ "$(meta host.zone)" = "$ZONE" ] ||
    fail "metadata host.zone is not $ZONE"
[ "$(meta source.executable.sha256)" = "$EXE_SHA" ] ||
    fail "metadata executable sha256 is not the rebuilt candidate literal"
[ "$(meta identity.v1.executable.sha256)" = "$V1_EXE_SHA" ] ||
    fail "metadata does not record the V1 executable hash as provenance"
[ "$(meta identity.v1.archive.zig.sha256)" = "$V1_ZIG_ARCHIVE_SHA" ] ||
    fail "metadata does not record the V1 Zig archive hash as provenance"
[ "$(meta identity.v1.measured)" = "no" ] ||
    fail "metadata does not record that V1 was not measured"
[ "$(meta identity.measured.class)" = "rebuilt-release-candidate" ] ||
    fail "metadata does not label the measured identity a rebuilt release candidate"
[ "$(meta identity.measured.executable.sha256)" = "$EXE_SHA" ] ||
    fail "metadata measured executable hash disagrees with the measured literal"
[ "$(meta identity.measured.archive.zig.sha256)" = "$ZIG_ARCHIVE_SHA" ] ||
    fail "metadata measured Zig archive hash disagrees with the measured literal"
[ "$(meta identity.exact_reproduction.archive.zig.match)" = "yes" ] ||
    fail "metadata does not record the exact archive reproduction"
[ "$(meta identity.exact_reproduction.walk_fast.sha256)" = "$V1_WALK_FAST_SHA" ] ||
    fail "metadata does not record the exact walk_fast reproduction"
[ "$(meta identity.exact_reproduction.executable.sha256)" = "$EXACT_REBUILD_EXE_SHA" ] ||
    fail "metadata does not record the exact-rebuild executable mismatch"
[ "$(meta identity.reconstitution.path.dependence)" = "walk_fast.o-depends-on-source-path" ] ||
    fail "metadata does not record the path-dependence finding"
[ "$(meta identity.reconstitution)" = "rebuild-87e66e1-pinned-source-path" ] ||
    fail "metadata does not record the reconstitution provenance"
[ "$EXE_SHA" != "$V1_EXE_SHA" ] ||
    fail "the measured executable is labelled V1"
[ "$(meta source.executable.path)" = ".lake/build/bin/zigolean-releasefast-entry-check" ] ||
    fail "metadata executable path is not the recorded relative path"
[ "$(meta source.archive.zig.sha256)" = "$ZIG_ARCHIVE_SHA" ] ||
    fail "metadata Zig archive sha256 is not the recorded literal"
[ "$(meta source.archive.baseline.sha256)" = "$BASE_ARCHIVE_SHA" ] ||
    fail "metadata baseline archive sha256 is not the recorded literal"
[ "$(meta source.response.sha256)" = "$RESPONSE_SHA" ] ||
    fail "metadata response sha256 is not the recorded literal"
[ "$(meta source.response.lines)" = "$RESPONSE_LINES" ] ||
    fail "metadata response line count is not $RESPONSE_LINES"
[ "$(meta source.substitution)" = "zig-to-baseline-one-token" ] ||
    fail "metadata does not record the one-token substitution"
[ "$(meta source.driver.path)" = "kernel/json/bench/baseline.c" ] ||
    fail "metadata driver path is not the recorded one"
[ "$(meta source.driver.sha256)" = "$DRIVER_SHA" ] ||
    fail "metadata driver sha256 is not the recorded literal"
[ "$(meta source.pinned_tree.archive.sha256)" = "$TREE_ARCHIVE_SHA" ] ||
    fail "metadata pinned-tree archive sha256 is not the recorded literal"
[ "$(meta source.sha256sums.sha256)" = "$SHA256SUMS_SHA" ] ||
    fail "metadata SHA256SUMS sha256 is not the recorded literal"
if [ -f "$repo/source-verification/SHA256SUMS" ]; then
    [ "$(sha256sum "$repo/source-verification/SHA256SUMS" | cut -d' ' -f1)" = "$SHA256SUMS_SHA" ] ||
        fail "source-verification/SHA256SUMS does not hash to the recorded literal"
else
    fail "blocked: historical source-verification/SHA256SUMS is absent from the zjson checkout; recorded sha256 $SHA256SUMS_SHA cannot be verified"
fi

[ "$(ident response.sha256)" = "$RESPONSE_SHA" ] ||
    fail "identity response sha256 is not the recorded literal"
[ "$(ident response.lines)" = "$RESPONSE_LINES" ] ||
    fail "identity response line count is not $RESPONSE_LINES"
[ "$(ident response.archive.zig.occurrences)" = 1 ] ||
    fail "identity does not record one Zig archive occurrence"
[ "$(ident response.archive.baseline.occurrences)" = 0 ] ||
    fail "identity does not record zero baseline archive occurrences"
[ "$(ident response.output_flag)" = "absent" ] ||
    fail "identity does not record the absent output flag"
[ "$(ident substitution.archive.zig.occurrences)" = 0 ] ||
    fail "identity does not record zero Zig occurrences after substitution"
[ "$(ident substitution.archive.baseline.occurrences)" = 1 ] ||
    fail "identity does not record one baseline occurrence after substitution"
is64 "$(ident substitution.normalised.sha256)" ||
    fail "identity normalised response hash is not 64-hex"
[ "$(ident substitution.diff.lines)" = 1 ] ||
    fail "identity does not record a one-line substitution"
[ "$(ident archive.zig.sha256)" = "$ZIG_ARCHIVE_SHA" ] ||
    fail "identity Zig archive sha256 is not the recorded literal"
[ "$(ident archive.baseline.sha256)" = "$BASE_ARCHIVE_SHA" ] ||
    fail "identity baseline archive sha256 is not the recorded literal"
[ "$(ident archive.zig.members)" = 16 ] ||
    fail "identity Zig archive member count is not 16"
[ "$(ident archive.baseline.members)" = 13 ] ||
    fail "identity baseline archive member count is not 13"
for pair in \
    "tape_native 854dbbf37873c985537bd67d660b876c50f3cf244a672355b3b5560047f106a9" \
    "tape_abi c50494e2f10262f985c9a5243bceb2fb4a1561fa3a976af57fa4074f026e0f8e" \
    "tape_abi_zig 835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966" \
    "tape_flat_zig f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620" \
    "c_helpers 0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5" \
    "walk_fast 4369c7530fe58a09e808b4a2ba6c269008f82b42a6aef797c43b8d48b72710bc"; do
    set -- $pair
    [ "$(ident "object.$1.sha256")" = "$2" ] ||
        fail "identity object $1 sha256 is not the recorded literal"
done
is64 "$(ident croute.sha256)" ||
    fail "identity C-route sha256 is not 64-hex"
[ "$(ident croute.sha256)" != "$EXE_SHA" ] ||
    fail "identity C-route hash equals the release executable's hash"
for pair in \
    "leanllvm_json_tape_flat_zig defined" \
    "leanllvm_json_zig_walk_val_nopol defined" \
    "leanllvm_json_zig_walk_val_pol defined" \
    "leanllvm_json_zig_walk_empty defined"; do
    set -- $pair
    [ "$(ident "symbol.release.$1")" = "$2" ] ||
        fail "identity does not record release $1 as $2"
done
for sym in leanllvm_json_tape_flat_zig leanllvm_json_zig_walk_val_nopol \
    leanllvm_json_zig_walk_val_pol leanllvm_json_zig_walk_empty; do
    [ "$(ident "symbol.croute.$sym")" = "absent" ] ||
        fail "identity does not record C-route $sym as absent"
done
[ "$(ident symbol.croute.leanllvm_json_tape_native)" = "defined" ] ||
    fail "identity does not record the C-route adapter symbol"
[ "$(ident symbol.croute.leanllvm_json_tape)" = "defined" ] ||
    fail "identity does not record the committed C producer symbol"

# --- 4b. the pre-timing differential artifact ------------------------------

dif=$exp/differential
dmeta() { awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$dif/metadata.txt"; }
drun() { awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$dif/run.txt"; }

( cd "$dif" && sha256sum --check --strict manifest.sha256 ) >/dev/null 2>&1 ||
    fail "differential manifest.sha256 does not verify the tracked artifact"
[ "$(sha256sum "$dif/public.obs" | cut -d' ' -f1)" = "$DIFF_OBS_SHA" ] ||
    fail "differential public.obs sha256 is not the golden observation stream"
[ "$(wc -l < "$dif/public.obs")" = 45 ] ||
    fail "differential public.obs does not carry 45 rows"
[ "$(grep -c 'class=agree' "$dif/public.obs")" = 45 ] ||
    fail "differential public.obs does not carry 45 agree classes"
[ "$(grep -c 'first_diff=none' "$dif/public.obs")" = 45 ] ||
    fail "differential public.obs does not carry 45 first_diff=none rows"
grep -qx 'compare: 45 rows agree, 0 divergences' "$dif/compare.txt" ||
    fail "differential compare.txt is not 45 rows agree, 0 divergences"
grep -qx 'control-none: ok' "$dif/controls-run.txt" ||
    fail "differential controls-run.txt does not record the no-op pass"
for pair in \
    "word nat.words" "count nat.count" "tokens nat.tokens" \
    "status nat.status" "error nat.error" "limits limits" \
    "coverage coverage" "outcome outcome" "name name" "class class"; do
    set -- $pair
    grep -qx -- "--control-$1: exit 1 field=$2" "$dif/controls-run.txt" ||
        fail "differential control $1 did not fail on its intended field $2"
done
[ "$(dmeta exe.entry.sha256)" = "$EXE_SHA" ] ||
    fail "differential metadata executable hash is not the measured identity"
[ "$(dmeta archive.zig.sha256)" = "$ZIG_ARCHIVE_SHA" ] ||
    fail "differential metadata Zig archive is not the measured archive"
[ "$(dmeta archive.baseline.sha256)" = "$BASE_ARCHIVE_SHA" ] ||
    fail "differential metadata baseline archive is not the recorded baseline"
[ "$(awk '$1 == "object.sha256" && $2 == "walk_fast.o" { print $3; exit }' "$dif/metadata.txt")" = "$WALK_FAST_SHA" ] ||
    fail "differential metadata walk_fast.o is not the measured object"
[ "$(drun candidate.executable.sha256)" = "$EXE_SHA" ] ||
    fail "differential run.txt candidate executable is not the measured identity"
[ "$(drun public.obs.sha256)" = "$DIFF_OBS_SHA" ] ||
    fail "differential run.txt observation hash is not the golden stream"
[ "$(drun rows)" = 45 ] || fail "differential run.txt row count is not 45"
[ "$(drun divergences)" = 0 ] || fail "differential run.txt divergence count is not 0"
[ "$(drun ordering)" = "differential-before-pre-run" ] ||
    fail "differential run.txt does not record the pre-timing ordering"
dstart=$(drun started.utc)
dpre=$(pre stamp.utc)
[ -n "$dstart" ] && [ -n "$dpre" ] && [ "$dstart" \< "$dpre" ] ||
    fail "differential run.txt is not ordered before the pre-run stamp"
( cd "$dif" && sha256sum --check observations.sha256 ) >/dev/null 2>&1 ||
    fail "differential observations.sha256 does not verify its four files"

# --- 5. host, protocol, corpus and commands --------------------------------

u=$(meta host.uname)
c=$(meta host.cpu_model)
n=$(meta host.nproc)
for v in "$u" "$c" "$n" "$(meta host.hostname)"; do
    [ -n "$v" ] || fail "metadata host identity is incomplete"
done
[ "$(meta host.digest)" = "$(printf '%s\n%s\n%s\n' "$u" "$c" "$n" | sha256sum | cut -d' ' -f1)" ] ||
    fail "metadata host.digest does not hash the recorded host identity"
is64 "$(meta host.digest)" || fail "metadata host.digest is not 64-hex"
[ "$(meta host.digest)" = "$HOST_DIGEST" ] ||
    fail "metadata host.digest is not the recorded host digest"
[ "$(meta capture.rounds)" = 5 ] || fail "metadata rounds is not 5"
[ "$(meta capture.reps)" = 21 ] || fail "metadata reps is not 21"
[ "$(meta capture.warmups)" = 1 ] || fail "metadata warmups is not 1"
[ "$(meta capture.cpu)" = 0 ] || fail "metadata cpu pin is not 0"
[ "$(meta capture.settle_seconds)" = 2 ] || fail "metadata settle is not 2 seconds"
[ "$(meta capture.quiescence.pre)" = "load1_max=1.00 builds=none" ] ||
    fail "metadata does not record the pre-run quiescence rule"
[ "$(meta capture.quiescence)" = "steal_ticks=0 running_max=2 load1=recorded sample=single-awk" ] ||
    fail "metadata does not record the per-round quiescence rule"
[ "$(meta capture.amendment)" = "pre-scoring-quiescence-steal-and-running" ] ||
    fail "metadata does not record the pre-scoring amendment"
[ "$(meta capture.stdout)" = "/dev/null" ] ||
    fail "metadata does not record the /dev/null child stdout"
[ "$(meta corpus.valid)" = 10 ] || fail "metadata corpus.valid is not 10"
[ "$(meta corpus.refusals)" = 18 ] || fail "metadata corpus.refusals is not 18"
[ "$(meta corpus.manifest.sha256)" = "$MANIFEST_SHA" ] ||
    fail "metadata corpus.manifest.sha256 is not the tracked manifest hash"
[ "$(meta corpus.refusals.sha256)" = "$REFUSALS_SHA" ] ||
    fail "metadata corpus.refusals.sha256 is not the tracked refusal hash"
[ "$(sha256sum "$manifest" | cut -d' ' -f1)" = "$MANIFEST_SHA" ] ||
    fail "the tracked manifest does not hash to the recorded value"
[ "$(sha256sum "$refusals" | cut -d' ' -f1)" = "$REFUSALS_SHA" ] ||
    fail "the tracked refusal table does not hash to the recorded value"
[ "$(meta limits.default)" = "1048576,128,1048576" ] ||
    fail "metadata limits are not Limits.default"
run_command=$(meta run.command)
case $run_command in
    *'$V1_ROOT'*'$CORPUS'*'e2e-run.sh'*'--out $V2_OUT'*) ;;
    *) fail "metadata run.command is not the templated capture invocation" ;;
esac
case $run_command in
    *'/tmp/'*|*'/home/'*) fail "metadata run.command carries a machine-local path" ;;
esac
case $(meta analyse.command) in
    *e2e-analyze.awk*mode=process*mode=inproc*) ;;
    *) fail "metadata analyse.command is not the templated analysis" ;;
esac
case $(meta verify.command) in
    *checks/verify-e2e.sh*) ;;
    *) fail "metadata verify.command does not name the verifier" ;;
esac
for t in tool.cc tool.leanc tool.lean tool.lake tool.zig tool.taskset \
    tool.awk tool.sha256sum tool.nm tool.ar; do
    [ -n "$(meta "$t")" ] || fail "metadata $t is empty"
done

# --- 6. no machine-local path in tracked text ------------------------------

for f in "$exp"/*.txt "$exp"/*.tsv "$record" "$module"; do
    [ -f "$f" ] || continue
    if grep -Eq '(^|[[:space:]])/(tmp|home)/' "$f"; then
        fail "$(basename "$f") carries a machine-local path"
    fi
done

post() { awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$exp/post-run.txt"; }
[ "$(post executable.pre.sha256)" = "$EXE_SHA" ] ||
    fail "post-run executable.pre.sha256 is not the measured identity"
[ "$(post executable.post.sha256)" = "$EXE_SHA" ] ||
    fail "post-run executable.post.sha256 is not the measured identity"
[ "$(post croute.pre.sha256)" = "$(meta source.croute.sha256)" ] ||
    fail "post-run croute.pre.sha256 disagrees with metadata"
[ "$(post croute.post.sha256)" = "$(meta source.croute.sha256)" ] ||
    fail "post-run croute.post.sha256 disagrees with metadata"
[ "$(post driver_binary.pre.sha256)" = "$(meta source.driver_binary.sha256)" ] ||
    fail "post-run driver_binary.pre.sha256 disagrees with metadata"
[ "$(post driver_binary.post.sha256)" = "$(meta source.driver_binary.sha256)" ] ||
    fail "post-run driver_binary.post.sha256 disagrees with metadata"
[ "$(post unchanged)" = 1 ] ||
    fail "post-run does not record the unchanged identity"

# --- 6b. the pre-run quiet gate record ------------------------------------

[ "$(awk '$1 == "verdict" { print $2; exit }' "$exp/quiescence.txt")" = passed ] ||
    fail "quiescence.txt verdict is not passed"
ql=$(awk '$1 == "load1" { print $2; exit }' "$exp/quiescence.txt")
if [ -z "$ql" ] || ! awk -v l="$ql" 'BEGIN { exit !(l + 0 <= 1.00) }'; then
    fail "quiescence.txt load1 is above 1.00"
fi
[ "$(awk '$1 == "builds" { print $2; exit }' "$exp/quiescence.txt")" = none ] ||
    fail "quiescence.txt records a build process"
[ "$(awk '$1 == "nproc" { print $2; exit }' "$exp/quiescence.txt")" = "$(meta host.nproc)" ] ||
    fail "quiescence.txt nproc does not equal metadata host.nproc"

# --- 7. equality -----------------------------------------------------------

eq_problems=$(awk -F'\t' -v cases="$exp/cases.tsv" '
    BEGIN {
        while ((getline l < cases) > 0) {
            if (l == "") continue
            split(l, f, "\t")
            if (f[1] == "name") continue
            sec[f[1]] = f[2]; want[f[1]] = f[3]
        }
        close(cases)
        hdr = "document\tsection\texpected\trow_bytes\trelease_sha256\tcroute_sha256\tidentical\tclass\tfirst_diff\tref_status\tnat_status\tref_count\tnat_count\tref_error\tnat_error"
    }
    NR == 1 {
        if ($0 != hdr) print "header is not the recorded one"
        next
    }
    {
        if (NF != 15) { print "row " $1 " does not carry 15 fields"; next }
        d = $1
        if (!(d in want)) { print "row " d " is outside the case table"; next }
        if (d in seen) print "duplicate row " d
        seen[d] = 1
        if ($2 != sec[d]) print "row " d " section is not " sec[d]
        if ($3 != want[d]) print "row " d " expected is not " want[d]
        if ($4 + 0 <= 0) print "row " d " row_bytes is not positive"
        if (length($5) != 64 || $5 !~ /^[0-9a-f]+$/) print "row " d " release hash is not 64-hex"
        if (length($6) != 64 || $6 !~ /^[0-9a-f]+$/) print "row " d " C-route hash is not 64-hex"
        if ($5 != $6) print "row " d " hashes differ"
        if ($7 != "1") print "row " d " is not identical"
        if ($8 != "agree") print "row " d " is not class=agree"
        if ($9 != "none") print "row " d " has first_diff " $9
        if ($10 != $11) print "row " d " statuses differ"
        if ($12 != $13) print "row " d " counts differ"
        if ($14 != $15) print "row " d " errors differ"
    }
    END {
        n = 0
        for (d in want) { if (!(d in seen)) print "no row for " d; n++ }
        if (n != 28) print "case table carries " n " documents"
        m = 0
        for (d in seen) m++
        if (m != 28) print "row count " m ", want 28"
    }
' "$exp/equality.tsv")
if [ -n "$eq_problems" ]; then
    fail "equality: $(printf '%s' "$eq_problems" | paste -sd ';' -)"
fi

# --- 8. process timings ----------------------------------------------------

proc_problems=$(awk -F'\t' -v manifest="$manifest" -v refusals="$refusals" '
    function val(token, key,   v) {
        v = token
        if (index(v, key "=") != 1) return ""
        sub("^" key "=", "", v)
        return v
    }
    BEGIN {
        while ((getline l < manifest) > 0) {
            if (l == "") continue
            split(l, f, "\t"); if (f[1] == "name") continue
            valid[f[1]] = 1; nvalid++
        }
        close(manifest)
        while ((getline l < refusals) > 0) {
            if (l == "") continue
            split(l, f, "\t"); if (f[1] == "name") continue
            refusal[f[1]] = 1
        }
        close(refusals)
    }
    $1 == "SAMPLE" { print "a SAMPLE row is retained" ; next }
    $1 == "PRE" {
        d = val($2, "doc"); a = val($3, "arm")
        if (!(d in valid)) print "PRE for a document outside the valid set: " d
        if (a != "release" && a != "croute") print "PRE names arm " a
        pre[d, a]++
        next
    }
    $1 == "ROUND" {
        d = val($2, "doc"); a = val($3, "arm"); r = val($4, "round")
        l = val($5, "load1"); s = val($6, "steal_ticks"); c = val($7, "cpu_ticks"); run = val($8, "running")
        if (!(d in valid)) print "ROUND for a document outside the valid set: " d
        if (a != "release" && a != "croute") print "ROUND names arm " a
        if (l == "" || l !~ /^[0-9]+(\.[0-9]+)?$/) print "ROUND " d " " a " load1 " l " is not recorded"
        if (s == "" || s + 0 != 0) print "ROUND " d " " a " steal_ticks " s " is not zero"
        if (c == "" || c !~ /^[0-9]+$/) print "ROUND " d " " a " cpu_ticks " c " is not numeric"
        if (run == "" || run + 0 > 2) print "ROUND " d " " a " running " run " above 2"
        round[d, a]++
        next
    }
    $1 == "ROUNDSTAT" {
        d = val($2, "doc"); a = val($3, "arm"); r = val($4, "round")
        n = val($5, "n"); med = val($6, "median_ns")
        if (n == "" || n + 0 != 21) print "ROUNDSTAT " d " " a " round " r " n is not 21"
        if (med == "" || med + 0 <= 0) print "ROUNDSTAT " d " " a " lacks a positive median_ns"
        roundstat[d, a]++
        next
    }
    $1 == "ROW" {
        d = val($2, "doc"); a = val($3, "arm"); n = val($4, "n"); med = val($5, "median_ns")
        if (n == "" || n + 0 != 105) print "ROW " d " " a " n is not 105"
        if (med == "" || med + 0 <= 0) print "ROW " d " " a " lacks a positive median_ns"
        row[d, a]++
        next
    }
    END {
        for (d in valid) {
            split("release croute", arms, " ")
            for (i = 1; i <= 2; i++) {
                a = arms[i]
                if ((pre[d, a] + 0) != 1) print "PRE count " pre[d, a] " for " d " " a
                if ((round[d, a] + 0) != 5) print "ROUND count " round[d, a] " for " d " " a
                if ((roundstat[d, a] + 0) != 5) print "ROUNDSTAT count " roundstat[d, a] " for " d " " a
                if ((row[d, a] + 0) != 1) print "ROW count " row[d, a] " for " d " " a
            }
        }
        for (d in refusal) {
            if ((d SUBSEP "release") in round || (d SUBSEP "croute") in round)
                print "refusal document " d " carries a timed row"
        }
    }
' "$exp/timings-process.tsv")
if [ -n "$proc_problems" ]; then
    fail "process timings: $(printf '%s' "$proc_problems" | paste -sd ';' -)"
fi

# --- 9. in-process timings -------------------------------------------------

inproc_problems=$(awk -F'\t' -v manifest="$manifest" '
    function val(token, key,   v) {
        v = token
        if (index(v, key "=") != 1) return ""
        sub("^" key "=", "", v)
        return v
    }
    BEGIN {
        while ((getline l < manifest) > 0) {
            if (l == "") continue
            split(l, f, "\t"); if (f[1] == "name") continue
            valid[f[1]] = 1
        }
        close(manifest)
    }
    $1 == "SAMPLE" { print "a SAMPLE row is retained"; next }
    $1 == "PROV" {
        k = $2; v = $2
        sub(/=.*/, "", k); sub(/^[^=]*=/, "", v)
        prov[k] = v
        next
    }
    $1 == "ARM" {
        n = val($2, "name"); p = val($3, "present")
        arm[n] = p + 0
        next
    }
    $1 == "ROUND" {
        d = val($2, "doc"); l = val($4, "load1"); s = val($5, "steal_ticks"); r = val($7, "running")
        if (!(d in valid)) print "ROUND for a document outside the valid set: " d
        if (l == "" || l !~ /^[0-9]+(\.[0-9]+)?$/) print "ROUND " d " load1 " l " is not recorded"
        if (s == "" || s + 0 != 0) print "ROUND " d " steal_ticks " s " is not zero"
        if (r == "" || r + 0 > 2) print "ROUND " d " running " r " above 2"
        round[d]++
        next
    }
    $1 == "ROUNDSTAT" {
        d = val($2, "doc"); a = val($3, "arm"); n = val($5, "n"); med = val($6, "median_ns")
        if (n == "" || n + 0 != 21) print "ROUNDSTAT " d " " a " n is not 21"
        if (med == "" || med + 0 <= 0) print "ROUNDSTAT " d " " a " lacks a positive median_ns"
        rs[d, a]++
        next
    }
    $1 == "ROW" {
        d = val($2, "doc"); a = val($3, "arm"); n = val($4, "n")
        if (n == "" || n + 0 != 105) print "ROW " d " " a " n is not 105"
        row[d, a]++
        next
    }
    $1 == "PAIR" {
        d = val($2, "doc"); a = val($3, "a"); b = val($4, "b")
        if (a == "walk-zig" && b == "walk-flat") pair[d]++
        pairs[d]++
        next
    }
    END {
        if (prov["rounds"] + 0 != 5) print "PROV rounds is not 5"
        if (prov["reps"] + 0 != 21) print "PROV reps is not 21"
        split("walk-committed walk-flat native-entry walk-zig", arms, " ")
        for (i = 1; i <= 4; i++)
            if (arm[arms[i]] + 0 != 1) print "ARM " arms[i] " is not present"
        for (d in valid) {
            if (round[d] + 0 != 5) print "in-process ROUND count " round[d] " for " d
            if (pairs[d] + 0 != 3) print "in-process PAIR count " pairs[d] " for " d
            if (pair[d] + 0 != 1) print "walk-zig/walk-flat PAIR count " pair[d] " for " d
            for (i = 1; i <= 4; i++) {
                a = arms[i]
                if (rs[d, a] + 0 != 5) print "ROUNDSTAT count " rs[d, a] " for " d " " a
                if (row[d, a] + 0 != 1) print "ROW count " row[d, a] " for " d " " a
            }
        }
    }
' "$exp/timings-inproc-zig.tsv")
if [ -n "$inproc_problems" ]; then
    fail "in-process timings: $(printf '%s' "$inproc_problems" | paste -sd ';' -)"
fi

# --- 10. summary shape, within flags and gate results ----------------------

[ "$(grep -c '^MODE' "$exp/summary.tsv" || true)" = 2 ] ||
    fail "summary.tsv does not carry exactly two MODE blocks"
[ "$(awk '$1 == "MODE" { print $2 }' "$exp/summary.tsv" | paste -sd, -)" = "process,inproc" ] ||
    fail "summary.tsv mode blocks are not process,inproc in that order"

gate_problems=$(awk -F'\t' '
    $1 == "MODE" { mode = $2; next }
    $1 == "DOC" {
        p = $3 + 0; w = $5 + 0
        if (w != (p <= 1100000 ? 1 : 0))
            print mode " DOC " $2 " within10=" w " disagrees with ppm=" p
        if (p > 1100000) above[mode] = (above[mode] == "" ? $2 : above[mode] "," $2)
        next
    }
    $1 == "AGG" {
        for (i = 2; i <= NF; i++) {
            k = $i; v = $i
            sub(/=.*/, "", k); sub(/^[^=]*=/, "", v)
            agg[$2, k] = v
        }
        mode = $2
        next
    }
    END {
        split("process inproc", ms, " ")
        for (i = 1; i <= 2; i++) {
            m = ms[i]
            if (agg[m, "within10_all"] == "") { print "no AGG row for " m; continue }
            want_exp = (above[m] == "") ? "none" : above[m]
            if (agg[m, "exceptions"] != want_exp)
                print m " AGG exceptions=" agg[m, "exceptions"] " but above-threshold rows are " want_exp
            if (m == "process") {
                want = (agg[m, "within10_all"] == "1" && agg[m, "within10_median"] == "1") ? "pass" : "fail"
                if (agg[m, "e2e"] != want)
                    print "process end-to-end gate result " agg[m, "e2e"] " is not " want
            } else {
                want = (agg[m, "within10_median"] == "1") ? "pass" : "fail"
                if (agg[m, "walk"] != want)
                    print "inproc walk gate result " agg[m, "walk"] " is not " want
            }
        }
    }
' "$exp/summary.tsv")
if [ -n "$gate_problems" ]; then
    fail "summary gates: $(printf '%s' "$gate_problems" | paste -sd ';' -)"
fi

# The two timings files have different names; derive each explicitly.
derived_process=$(awk -f "$analyzer" -v mode=process \
    -v manifest="$manifest" -v refusals_file="$refusals" \
    -v equality_file="$exp/equality.tsv" "$exp/timings-process.tsv" 2>/dev/null)
rc=$?
if [ "$rc" != 0 ]; then
    fail "e2e-analyze.awk failed on the process timings"
elif [ "$derived_process" != "$(block process)" ]; then
    fail "summary.tsv process block is not the analysis of the recorded rows"
fi
derived_inproc=$(awk -f "$analyzer" -v mode=inproc \
    -v manifest="$manifest" -v refusals_file="$refusals" \
    "$exp/timings-inproc-zig.tsv" 2>/dev/null)
rc=$?
if [ "$rc" != 0 ]; then
    fail "e2e-analyze.awk failed on the in-process timings"
elif [ "$derived_inproc" != "$(block inproc)" ]; then
    fail "summary.tsv inproc block is not the analysis of the recorded rows"
fi

# --- 11. the record module's two lists and gate results --------------------

lean_list() {
    awk -v name="$1" '
        $0 == "def " name " : List (String × Nat) :=" { on = 1; next }
        on && $0 == "  []" { exit }
        on && $0 == "  [" { next }
        on && $0 == "  ]" { exit }
        on {
            line = $0
            if (line !~ /^  \("[^"]+", [0-9]+\),$/) { print "bad\t" line; next }
            s = line
            sub(/^  \("/, "", s); sub(/", .*/, "", s)
            p = line
            sub(/^  \("[^"]+", /, "", p); sub(/\),$/, "", p)
            print s "\t" p
        }
    ' "$module"
}
if [ ! -f "$module" ]; then
    fail "the record module is missing"
else
    [ "$(grep -qE '^def processGatePpm : Nat := 1100000$' "$module" && echo yes)" = yes ] ||
        fail "Bench.lean process gate threshold is not 1100000"
    [ "$(grep -qE '^def walkGatePpm : Nat := 1100000$' "$module" && echo yes)" = yes ] ||
        fail "Bench.lean walk gate threshold is not 1100000"
    grep -q 'sorry' "$module" && fail "Bench.lean carries sorry"
    grep -q 'native_decide' "$module" && fail "Bench.lean carries native_decide"

    module_literal() {
        awk -v name="$1" '
            $0 ~ "^def " name " : String :=" {
                line = $0
                sub(/^.*:= */, "", line)
                if (line ~ /^".*"$/) { gsub(/"/, "", line); print line; exit }
                getline
                gsub(/^[ \t]*"|"[ \t]*$/, "", $0)
                print
                exit
            }
        ' "$module"
    }
    for pair in \
        "benchItem V2" \
        "benchBaseRevision 87e66e1" \
        "benchExecutable zigolean-releasefast-entry-check" \
        "benchExecutablePath .lake/build/bin/zigolean-releasefast-entry-check" \
        "benchIdentityClass rebuilt-release-candidate" \
        "benchReconstitution rebuild-87e66e1-pinned-source-path" \
        "benchExecutableSha256 $EXE_SHA" \
        "benchV1ExecutableSha256 $V1_EXE_SHA" \
        "benchArchiveZigSha256 $ZIG_ARCHIVE_SHA" \
        "benchV1ArchiveZigSha256 $V1_ZIG_ARCHIVE_SHA" \
        "benchArchiveBaselineSha256 $BASE_ARCHIVE_SHA" \
        "benchResponseSha256 $RESPONSE_SHA" \
        "benchDriverSha256 $DRIVER_SHA"; do
        set -- $pair
        [ "$(module_literal "$1")" = "$2" ] ||
            fail "Bench.lean $1 is not the recorded literal"
    done

    # The simple awk above is replaced by explicit per-list comparison.
    for spec in "processRatiosPpm process" "walkRatiosPpm inproc"; do
        set -- $spec
        listname=$1
        mode=$2
        rows=$(lean_list "$listname")
        bad=$(printf '%s\n' "$rows" | awk -F'\t' '$1 == "bad" { print $2 }')
        [ -z "$bad" ] || fail "Bench.lean $listname has a row outside the recorded shape"
        clean=$(printf '%s\n' "$rows" | awk -F'\t' '$1 != "bad" { print }')
        n=$(printf '%s\n' "$clean" | awk 'NF { n++ } END { print n + 0 }')
        [ "$n" = 10 ] || fail "Bench.lean $listname does not carry ten rows"
        dups=$(printf '%s\n' "$clean" | awk -F'\t' 'NF { if (seen[$1]++) print $1 }')
        [ -z "$dups" ] || fail "Bench.lean $listname repeats a document"
        mismatch=$(printf '%s\n' "$clean" | awk -F'\t' -v mode="$mode" -v summary="$exp/summary.tsv" '
            BEGIN {
                m = ""
                while ((getline l < summary) > 0) {
                    split(l, f, "\t")
                    if (f[1] == "MODE") m = f[2]
                    else if (f[1] == "DOC" && m == mode) want[f[2]] = f[3] + 0
                }
                close(summary)
            }
            NF {
                if (!($1 in want)) print $1 " is not a summary document"
                else if (($2 + 0) != want[$1]) print $1 " ppm " $2 " != " want[$1]
                seen[$1] = 1
            }
            END { for (d in want) if (!(d in seen)) print "missing " d }
        ')
        [ -z "$mismatch" ] ||
            fail "Bench.lean $listname disagrees with the summary: $(printf '%s' "$mismatch" | paste -sd ';' -)"
    done

    # The gate results stated in the module must equal the derived ones.
    pg=$(grep -E '^theorem processGate : processGatePass = (true|false)' "$module" |
        head -1 | sed -E 's/.*= (true|false).*/\1/')
    wg=$(grep -E '^theorem walkGate : walkGatePass = (true|false)' "$module" |
        head -1 | sed -E 's/.*= (true|false).*/\1/')
    e2e=$(awk -F'\t' '$1 == "AGG" && $2 == "process" {
        for (i = 2; i <= NF; i++) { k = $i; v = $i; sub(/=.*/, "", k); sub(/^[^=]*=/, "", v)
            if (k == "e2e") print v }
    }' "$exp/summary.tsv")
    walk=$(awk -F'\t' '$1 == "AGG" && $2 == "inproc" {
        for (i = 2; i <= NF; i++) { k = $i; v = $i; sub(/=.*/, "", k); sub(/^[^=]*=/, "", v)
            if (k == "walk") print v }
    }' "$exp/summary.tsv")
    want_pg=false; [ "$e2e" = "pass" ] && want_pg=true
    want_wg=false; [ "$walk" = "pass" ] && want_wg=true
    [ "$pg" = "$want_pg" ] ||
        fail "Bench.lean processGate result ${pg:-absent} is not the summary's $e2e"
    [ "$wg" = "$want_wg" ] ||
        fail "Bench.lean walkGate result ${wg:-absent} is not the summary's $walk"
fi

# --- 12. the exact non-claim sentences -------------------------------------

for phrase in \
    'no fresh simdjson or yyjson comparison is made or claimed' \
    'the historical C figures keep their original build label and are not reproduced' \
    'no comparison with another host, session, or a third executable build is claimed' \
    'no Lean-model execution, allocation or deployment result is claimed' \
    'the process-level gate does not resolve producer-level differences; the in-process arms are reported separately' \
    'this record is an end-to-end measurement of the named release executable against the named C route, not a theorem and not a publicTarget result'; do
    grep -qF -- "$phrase" "$record" || fail "RECORD-V2.md lacks the non-claim: $phrase"
    grep -qF -- "$phrase" "$module" || fail "Bench.lean lacks the non-claim: $phrase"
done

# --- 13. the frozen historical labels --------------------------------------

badstatus=$(awk -F'\t' 'NR > 1 && NF && $7 != "historical-not-reproduced" { print $1; exit }' "$hist")
[ -z "$badstatus" ] ||
    fail "historical table marks $badstatus with a status other than historical-not-reproduced"

# --- 14. axioms census -----------------------------------------------------

axioms_problems=$(awk '
    /sorryAx/ { print "sorryAx is present" }
    /Lean.ofReduceBool/ { print "Lean.ofReduceBool from native_decide is present" }
    /depends on axioms:/ {
        line = $0
        sub(/.*depends on axioms: *\[/, "", line)
        sub(/\].*/, "", line)
        n = split(line, a, /, */)
        for (i = 1; i <= n; i++) {
            x = a[i]
            gsub(/^[ \t]+|[ \t]+$/, "", x)
            if (x != "propext" && x != "Classical.choice" && x != "Quot.sound")
                print "disallowed axiom " x
        }
    }
' "$exp/axioms.txt")
if [ -n "$axioms_problems" ]; then
    fail "axioms: $(printf '%s' "$axioms_problems" | paste -sd ';' -)"
fi
for name in processGate walkGate benchNonClaims_named benchNonClaims_count; do
    grep -qF -- "$name" "$exp/axioms.txt" ||
        fail "axioms.txt does not report $name"
done

# --- 15. frozen paths unchanged under git ----------------------------------

if git -C "$repo" rev-parse --git-dir >/dev/null 2>&1; then
    git -C "$repo" diff --exit-code --quiet -- \
        Zjson/ReleaseFast/Benchmark/RECORD.md \
        Zjson/ReleaseFast/Benchmark/COMPETITORS.md \
        Zjson/ReleaseFast/Benchmark/run.sh \
        Zjson/ReleaseFast/Benchmark/rate.awk \
        Zjson/ReleaseFast/Benchmark/expected \
        Zjson/ReleaseFast/Benchmark/checks/verify.sh \
        Zjson/ReleaseFast/Differential \
        Zjson/ReleaseFast/Public/Delivery.lean \
        Zjson/ReleaseFast/Public/Checks.lean \
        Zjson/ReleaseFast/Public/Target.lean \
        Zjson/ReleaseFast/Public/Freeze.lean \
        Zjson/ReleaseFast/Public/FREEZE.md \
        Zjson/ReleaseFast/Public/Output.lean \
        Zjson/ReleaseFast/Public/Staging.lean \
        Zjson/ReleaseFast/Public/Walk.lean \
        Zjson/ReleaseFast/Release \
        lakefile.toml README.md docs ||
        fail "a frozen path is not byte-identical under git"
else
    printf 'verify-e2e: note: not a git checkout; skipped the frozen-path diff\n'
fi

# --- 16. raw bundle listing shape ------------------------------------------

if ! awk '
    NF == 2 && $1 ~ /^[0-9a-f]+$/ {
        if (length($1) != 64) bad = 1
        if (index($2, "V2_OUT/") != 1) bad = 1
        n++
        next
    }
    { bad = 1 }
    END { if (n == 0) bad = 1; exit bad ? 1 : 0 }
' "$exp/raw-bundle.sha256"; then
    fail "raw-bundle.sha256 is not a listing of V2_OUT/ paths with 64-hex hashes"
fi
for need in run.log metadata.txt summary.tsv croute baseline-zig \
    timings-process.raw.tsv timings-inproc-zig.raw.tsv; do
    awk -v want="V2_OUT/$need" -F'  ' '$2 == want { f = 1 } END { exit !f }' \
        "$exp/raw-bundle.sha256" ||
        fail "raw-bundle.sha256 does not list $need"
done

# --- 17. the reported counts ----------------------------------------------

proc_docs=$(awk '$1 == "DOC" { n++ } END { print n + 0 }' <(block process))
inproc_docs=$(awk '$1 == "DOC" { n++ } END { print n + 0 }' <(block inproc))
eq_rows=$(awk 'NR > 1 && NF { n++ } END { print n + 0 }' "$exp/equality.tsv")
e2e=$(awk -F'\t' '$1 == "AGG" && $2 == "process" {
    for (i = 2; i <= NF; i++) { k = $i; v = $i; sub(/=.*/, "", k); sub(/^[^=]*=/, "", v); if (k == "e2e") print v } }' "$exp/summary.tsv")
walk=$(awk -F'\t' '$1 == "AGG" && $2 == "inproc" {
    for (i = 2; i <= NF; i++) { k = $i; v = $i; sub(/=.*/, "", k); sub(/^[^=]*=/, "", v); if (k == "walk") print v } }' "$exp/summary.tsv")
e2e_med=$(awk -F'\t' '$1 == "AGG" && $2 == "process" {
    for (i = 2; i <= NF; i++) { k = $i; v = $i; sub(/=.*/, "", k); sub(/^[^=]*=/, "", v); if (k == "median_ppm") print v } }' "$exp/summary.tsv")
walk_med=$(awk -F'\t' '$1 == "AGG" && $2 == "inproc" {
    for (i = 2; i <= NF; i++) { k = $i; v = $i; sub(/=.*/, "", k); sub(/^[^=]*=/, "", v); if (k == "median_ppm") print v } }' "$exp/summary.tsv")
[ "$proc_docs" = 10 ] || fail "summary.tsv does not carry ten process DOC rows"
[ "$inproc_docs" = 10 ] || fail "summary.tsv does not carry ten in-process DOC rows"
[ "$eq_rows" = 28 ] || fail "equality.tsv does not carry 28 data rows"

# --- control matrix -------------------------------------------------------

mutate_metadata() { awk -v k="$1" -v v="$2" 'BEGIN { done = 0 }
    $1 == k && !done { print k " " v; done = 1; next }
    { print }' "$3/metadata.txt" > "$3/metadata.txt.new" &&
    mv "$3/metadata.txt.new" "$3/metadata.txt" && grep -q "^$1 $2$" "$3/metadata.txt"; }

control_ratio() {
    local f=$1/summary.tsv
    awk 'BEGIN { FS = OFS = "\t"; done = 0 }
        $1 == "MODE" { m = $2 }
        $1 == "DOC" && m == "process" && !done {
            $3 = $3 + 1000
            $4 = sprintf("%d.%06d", int($3 / 1000000), $3 % 1000000)
            done = 1
        }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" &&
        grep -q $'^DOC\t' "$f"
}
control_ratio_within10() {
    local f=$1/summary.tsv
    awk 'BEGIN { FS = OFS = "\t"; done = 0 }
        $1 == "MODE" { m = $2 }
        $1 == "DOC" && m == "process" && !done { $5 = 1 - $5; done = 1 }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f"
}
control_gate_result() {
    local f=$1/summary.tsv
    awk 'BEGIN { FS = OFS = "\t"; done = 0 }
        $1 == "AGG" && $2 == "process" && !done {
            for (i = 2; i <= NF; i++) if ($i ~ /^e2e=/) $i = ($i == "e2e=pass") ? "e2e=fail" : "e2e=pass"
            done = 1
        }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" && grep -q 'e2e=fail' "$f"
}
control_threshold() {
    local f=$1/gates.txt
    sed 's/threshold_ppm=1100000/threshold_ppm=1100001/' "$f" > "$f.new" &&
        mv "$f.new" "$f" && grep -q 'threshold_ppm=1100001' "$f"
}
control_gates_hash() {
    mutate_metadata gates.sha256 0000000000000000000000000000000000000000000000000000000000000000 "$1"
}
control_cases_hash() {
    mutate_metadata cases.sha256 0000000000000000000000000000000000000000000000000000000000000000 "$1"
}
control_corpus_hash() {
    mutate_metadata corpus.manifest.sha256 0000000000000000000000000000000000000000000000000000000000000000 "$1"
}
control_exe_hash() {
    mutate_metadata source.executable.sha256 0000000000000000000000000000000000000000000000000000000000000000 "$1"
}
control_host_digest() {
    mutate_metadata host.digest 0000000000000000000000000000000000000000000000000000000000000000 "$1"
}
control_equality_missing_row() {
    local f=$1/equality.tsv
    sed -i '$d' "$f" && [ "$(grep -c '' "$f")" = 28 ]
}
control_equality_hash() {
    local f=$1/equality.tsv
    awk 'BEGIN { FS = OFS = "\t"; done = 0 }
        NR > 1 && !done { $6 = ($6 ~ /^0/) ? "1" substr($6, 2) : "0" substr($6, 2); done = 1 }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" &&
        awk 'BEGIN { FS = "\t" } NR > 1 { exit !($5 != $6) }' "$f"
}
control_round_count() {
    local f=$1/timings-process.tsv
    awk 'BEGIN { FS = OFS = "\t"; done = 0 }
        $1 == "ROUNDSTAT" && !done {
            for (i = 2; i <= NF; i++) if ($i ~ /^n=/) $i = "n=20"
            done = 1
        }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" && grep -q 'n=20' "$f"
}
control_busy_round() {
    local f=$1/timings-process.tsv
    awk 'BEGIN { FS = OFS = "\t"; done = 0 }
        $1 == "ROUND" && !done {
            for (i = 2; i <= NF; i++) if ($i ~ /^running=/) $i = "running=3"
            done = 1
        }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" && grep -q 'running=3' "$f"
}
control_inproc_gate() {
    local f=$1/summary.tsv
    awk 'BEGIN { FS = OFS = "\t"; done = 0 }
        $1 == "AGG" && $2 == "inproc" && !done {
            for (i = 2; i <= NF; i++) if ($i ~ /^walk=/) $i = ($i == "walk=pass") ? "walk=fail" : "walk=pass"
            done = 1
        }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" && grep -q 'walk=fail' "$f"
}
control_walk_exception() {
    local f=$1/timings-inproc-zig.tsv
    awk 'BEGIN { FS = OFS = "\t"; done = 0 }
        $1 == "PAIR" && !done {
            a = ""; b = ""
            for (i = 2; i <= NF; i++) {
                if ($i ~ /^a=/) a = substr($i, 3)
                if ($i ~ /^b=/) b = substr($i, 3)
            }
            if (a == "walk-zig" && b == "walk-flat") {
                for (i = 2; i <= NF; i++) if ($i ~ /^ratio=/) $i = "ratio=1.500000"
                done = 1
            }
        }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" || return 1
    grep -q 'ratio=1.500000' "$f" || return 1
    local d=${1}
    awk -f "$analyzer" -v mode=inproc \
        -v manifest="$manifest" -v refusals_file="$refusals" \
        "$f" > "$d/summary-inproc.tsv" || return 1
    awk -v new="$d/summary-inproc.tsv" '
        BEGIN { while ((getline l < new) > 0) blk = blk l "\n"; blk = substr(blk, 1, length(blk) - 1) }
        $1 == "MODE" { if ($2 == "inproc") { print blk; skip = 1; next } else skip = 0 }
        !skip { print }
    ' "$d/summary.tsv" > "$d/summary.tsv.new" && mv "$d/summary.tsv.new" "$d/summary.tsv" || return 1
    awk 'BEGIN { FS = OFS = "\t" }
        $1 == "AGG" && $2 == "inproc" {
            for (i = 2; i <= NF; i++) if ($i ~ /^exceptions=/) $i = "exceptions=none"
        }
        { print }' "$d/summary.tsv" > "$d/summary.tsv.new" && \
        mv "$d/summary.tsv.new" "$d/summary.tsv" || return 1
    grep -q 'exceptions=none' "$d/summary.tsv"
}
control_quiet_pre() {
    local f=$1/quiescence.txt
    awk 'BEGIN { done = 0 }
        $1 == "load1" && !done { print "load1 9.900"; done = 1; next }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" && grep -q '^load1 9.900$' "$f"
}
control_machine_path() {
    printf 'machine.path /tmp/v2-capture\n' >> "$1/metadata.txt" &&
        grep -q '/tmp/v2-capture' "$1/metadata.txt"
}
control_sources_hash() {
    local f=$1/sources.sha256
    awk 'BEGIN { done = 0 }
        !done && NF == 2 { print "0000000000000000000000000000000000000000000000000000000000000000  " $2; done = 1; next }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" && grep -q '^0000000000000000' "$f"
}
control_non_claim() {
    local f=$1/RECORD-V2.md
    sed -i 's/no Lean-model execution, allocation or deployment result is claimed//' "$f" &&
        ! grep -qF 'no Lean-model execution, allocation or deployment result is claimed' "$f"
}
control_historical_status() {
    local f=$1/historical.tsv
    awk 'BEGIN { done = 0 }
        NR > 1 && !done && index($0, "historical-not-reproduced") {
            sub(/historical-not-reproduced/, "reproduced"); done = 1
        }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" && grep -q $'\treproduced\t' "$f"
}
control_v1_as_measured() {
    mutate_metadata identity.v1.measured yes "$1"
}
control_identity_missing() {
    local f=$1/metadata.txt
    sed -i '/^identity\.measured\.executable\.sha256 /d' "$f" &&
        ! grep -q '^identity.measured.executable.sha256 ' "$f"
}
control_hash_binding() {
    local f=$1/post-run.txt
    awk 'BEGIN { done = 0 }
        $1 == "executable.post.sha256" && !done {
            print $1 " 0000000000000000000000000000000000000000000000000000000000000000"; done = 1; next
        }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" &&
        grep -q '^executable.post.sha256 0000' "$f"
}
control_walk_fast_difference() {
    mutate_metadata identity.exact_reproduction.walk_fast.sha256 \
        0000000000000000000000000000000000000000000000000000000000000000 "$1"
}
control_differential_record() {
    local f=$1/differential/compare.txt
    sed -i 's/^compare: 45 rows agree, 0 divergences$/compare: 44 rows agree, 1 divergences/' "$f" &&
        grep -qx 'compare: 44 rows agree, 1 divergences' "$f"
}

controls_ok=0
controls_total=0
run_control() {
    local name=$1 marker=$2 mutator=$3
    local tmp out rc
    controls_total=$((controls_total + 1))
    tmp=$(mktemp -d) || { fail "control $name: cannot create a temporary directory"; return; }
    if ! cp -a "$exp/." "$tmp/"; then
        fail "control $name: cannot copy expected-v2/"
        rm -rf "$tmp"
        return
    fi
    if ! cp "$record" "$tmp/RECORD-V2.md" 2>/dev/null; then
        fail "control $name: cannot copy the record"
        rm -rf "$tmp"
        return
    fi
    if ! cp "$module" "$tmp/Bench.lean"; then
        fail "control $name: cannot copy the module"
        rm -rf "$tmp"
        return
    fi
    if ! cp "$bench/expected/historical.tsv" "$tmp/historical.tsv"; then
        fail "control $name: cannot copy the historical table"
        rm -rf "$tmp"
        return
    fi
    if ! "$mutator" "$tmp" >/dev/null 2>&1; then
        fail "control $name: the mutation did not apply"
        rm -rf "$tmp"
        return
    fi
    out=$(bash "$self" --expected "$tmp" 2>&1)
    rc=$?
    if [ "$rc" -eq 1 ] && printf '%s' "$out" | grep -qF -- "$marker"; then
        printf 'control %s: refused as required (%s)\n' "$name" "$marker"
        controls_ok=$((controls_ok + 1))
    else
        fail "control $name: not refused as required (exit $rc, marker '$marker')"
        printf '%s\n' "$out" | head -20 >&2
    fi
    rm -rf "$tmp"
}

noop_ok=0
run_noop() {
    local tmp out rc
    tmp=$(mktemp -d) || { fail "control no-op: cannot create a temporary directory"; return; }
    if ! cp -a "$exp/." "$tmp/"; then
        fail "control no-op: cannot copy expected-v2/"
        rm -rf "$tmp"
        return
    fi
    if ! cp "$record" "$tmp/RECORD-V2.md" 2>/dev/null ||
        ! cp "$module" "$tmp/Bench.lean" ||
        ! cp "$bench/expected/historical.tsv" "$tmp/historical.tsv"; then
        fail "control no-op: cannot stage the unmodified record"
        rm -rf "$tmp"
        return
    fi
    out=$(bash "$self" --expected "$tmp" 2>&1)
    rc=$?
    if [ "$rc" -eq 0 ]; then
        printf 'control no-op: accepted\n'
        noop_ok=1
    else
        fail "control no-op: the unchanged copy was not accepted (exit $rc)"
        printf '%s\n' "$out" | head -20 >&2
    fi
    rm -rf "$tmp"
}

if [ "$controls_only" = 1 ] || [ "$expected_override" = 0 ]; then
    run_control ratio "process block is not the analysis" control_ratio
    run_control ratio-within10 "within10" control_ratio_within10
    run_control gate-result "end-to-end gate result" control_gate_result
    run_control threshold "threshold" control_threshold
    run_control gates-hash "gates.sha256" control_gates_hash
    run_control cases-hash "cases.sha256" control_cases_hash
    run_control corpus-hash "corpus.manifest.sha256" control_corpus_hash
    run_control exe-hash "executable sha256" control_exe_hash
    run_control v1-as-measured "V1 was not measured" control_v1_as_measured
    run_control identity-missing "measured executable hash" control_identity_missing
    run_control hash-binding "post-run executable.post.sha256" control_hash_binding
    run_control walk-fast-difference "exact walk_fast reproduction" control_walk_fast_difference
    run_control differential-record "differential compare.txt" control_differential_record
    run_control host-digest "host.digest" control_host_digest
    run_control equality-missing-row "no row for" control_equality_missing_row
    run_control equality-hash "hashes differ" control_equality_hash
    run_control round-count "n is not 21" control_round_count
    run_control busy-round "running" control_busy_round
    run_control quiet-pre "load1" control_quiet_pre
    run_control inproc-gate "walk gate result" control_inproc_gate
    run_control walk-exception "exceptions" control_walk_exception
    run_control machine-path "machine-local path" control_machine_path
    run_control sources-hash "sources.sha256" control_sources_hash
    run_control non-claim "non-claim" control_non_claim
    run_control historical-status "historical-not-reproduced" control_historical_status
    run_noop
    printf 'controls: %d/%d mutations refused as required; no-op %s\n' \
        "$controls_ok" "$controls_total" "$([ "$noop_ok" = 1 ] && echo accepted || echo failed)"
fi

if [ "$fails" -eq 0 ]; then
    if [ "$controls_only" = 0 ] && [ "$expected_override" = 0 ]; then
        printf 'verify-e2e: ok; equality %s/28 identical; process gate %s (median %s ppm); walk gate %s (median %s ppm)\n' \
            "$eq_rows" "$e2e" "$e2e_med" "$walk" "$walk_med"
    fi
    exit 0
fi
printf 'verify-e2e: %d failure(s)\n' "$fails" >&2
exit 1
