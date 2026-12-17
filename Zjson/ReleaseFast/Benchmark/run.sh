#!/usr/bin/env bash
# Capture the ReleaseFast walk benchmark record.
#
#   export PIN_ARCHIVE_SHA256=$(awk '$1=="source.archive.sha256"{print $2}' \
#       perf/expected/metadata.txt)
#   bash Zigolean/ReleaseFast/Benchmark/run.sh --preflight
#   bash Zigolean/ReleaseFast/Benchmark/run.sh --out perf/out/r7-2026-12-05
#
# The measurement is `perf/run.sh` itself: this wrapper refuses a noisy host,
# stamps the quiet gate, forwards the capture unchanged, then derives the walk
# and write rates and stages the candidate identity files under
# `<out>/benchmark/`.  `perf/run.sh` remains the measurement layer and is not
# edited or wrapped at that boundary.
#
# Preconditions the wrapper does not create: the pinned tree at the pin's
# default path (or `LEAN_LLVM_SRC`), the pinned Zig and C toolchain on `PATH`,
# and a quiet host.  `perf/run.sh` refuses by name when any is absent.
#
# Exit: 0 success; 2 setup/preflight/quiet refusal; 3 build; 4 capture,
# equality or corpus; 5 analysis or artifact assembly.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
pin=$repo/source-verification/pin.env
perf=$repo/perf

if [ ! -f "$pin" ]; then
    printf 'setup: absent source-verification/pin.env\n' >&2
    exit 2
fi
# shellcheck source=../../../source-verification/pin.env
. "$pin"

src=${LEAN_LLVM_SRC:-$LEAN_LLVM_SRC_DEFAULT}
zig=${ZIG:-$ZIG_DEFAULT}

usage() {
    printf 'usage: run.sh [--preflight] [--out DIR]\n' >&2
    exit 2
}

die() {
    local code=$1
    shift
    printf 'fault: %s\n' "$*" >&2
    exit "$code"
}

require_pin() {
    printf '%s' "${PIN_ARCHIVE_SHA256:-}" | grep -Eq '^[0-9a-f]{64}$' ||
        die 2 "PIN_ARCHIVE_SHA256 must be set and 64 lowercase hex"
}

preflight_only=0
out=
while [ "$#" -gt 0 ]; do
    case $1 in
        --preflight) preflight_only=1 ;;
        --out)
            [ "$#" -ge 2 ] || usage
            out=$2
            shift
            ;;
        -h|--help) usage ;;
        *) usage ;;
    esac
    shift
done

require_pin
export PIN_ARCHIVE_SHA256 LEAN_LLVM_SRC="$src"

if [ "$preflight_only" = 1 ]; then
    exec bash "$perf/run.sh" --preflight
fi

[ -n "$out" ] || out=perf/out/r7-$(date -u +%Y-%m-%d)
case $out in
    /*) out_abs=$out ;;
    *) out_abs=$repo/$out ;;
esac
case $out_abs in
    "$perf/out/"*) ;;
    *) die 2 "--out must be under perf/out/" ;;
esac
if [ -e "$out_abs/run.log" ]; then
    die 2 "$out_abs already holds a capture; choose a fresh --out"
fi
mkdir -p "$out_abs/benchmark" || die 2 "cannot create $out_abs/benchmark"
out_rel=${out_abs#"$repo/"}

# Pre-run quiet gate.  The harness's own ROUND rows carry the during-run
# evidence; this gate refuses to start on a host that is already busy or
# already running a build.
qlog=$out_abs/benchmark/quiescence.txt
load1=$(awk '{ print $1 }' /proc/loadavg 2>/dev/null || true)
[ -n "$load1" ] || die 2 "cannot read /proc/loadavg"
builds=$(ps -eo comm= 2>/dev/null |
    grep -xE 'lake|lean|leanc|zig|clang|gcc|cc1|cc1plus|ld|lld|as' |
    LC_ALL=C sort -u | paste -sd, - || true)
[ -n "$builds" ] || builds=none
gate=passed
awk -v l="$load1" 'BEGIN { exit !(l + 0 <= 1.00) }' || gate=failed
[ "$builds" = none ] || gate=failed
verdict=failed
[ "$gate" = passed ] && verdict=passed
{
    printf 'at %s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
    printf 'uname %s\n' "$(uname -srm)"
    printf 'nproc %s\n' "$(nproc)"
    printf 'load1 %s\n' "$load1"
    printf 'builds %s\n' "$builds"
    printf 'gate load1<=1.00, steal_ticks=0\n'
    printf 'verdict %s\n' "$verdict"
} > "$qlog" || die 2 "cannot write $qlog"
if [ "$verdict" != passed ]; then
    cat "$qlog" >&2
    die 2 "host is not quiet; no timing was taken"
fi

T4_RUN_COMMAND="bash Zigolean/ReleaseFast/Benchmark/run.sh --out $out_rel" \
    bash "$perf/run.sh" --both --out "$out_rel"
rc=$?
[ "$rc" = 0 ] || exit "$rc"

# Candidate record artifacts, copied verbatim from the capture where they
# exist in it and derived where they do not.
b=$out_abs/benchmark
cp "$out_abs/metadata.txt" "$b/metadata.txt" || die 5 "cannot copy metadata.txt"
cp "$out_abs/summary.tsv" "$b/summary.tsv" || die 5 "cannot copy summary.tsv"
cp "$out_abs/fast/timings-filtered.tsv" "$b/timings-fast.tsv" ||
    die 5 "cannot copy the fast timings"
cp "$out_abs/safe/timings-filtered.tsv" "$b/timings-safe.tsv" ||
    die 5 "cannot copy the safe timings"
cp "$out_abs/manifest.tsv" "$b/manifest.tsv" || die 5 "cannot copy manifest.tsv"
cp "$out_abs/refusals.tsv" "$b/refusals.tsv" || die 5 "cannot copy refusals.tsv"

awk -f "$here/rate.awk" -v mode=fast "$b/timings-fast.tsv" > "$b/rates-fast.tsv" ||
    die 5 "rate derivation failed for the fast arm"
awk -f "$here/rate.awk" -v mode=safe "$b/timings-safe.tsv" > "$b/rates-safe.tsv" ||
    die 5 "rate derivation failed for the safe arm"

{
    printf 'item ReleaseFast walk and end-to-end benchmark\n'
    printf 'record Zigolean/ReleaseFast/Benchmark/RECORD.md\n'
    printf 'harness perf/run.sh\n'
    printf 'lane matched-walk\n'
    printf 'variants ReleaseFast,ReleaseSafe\n'
    printf 'rate.formula doc_s=1/(median_ns/1e9); mib_s=(bytes/1048576)/(median_ns/1e9); mword_s=(count/1e6)/(median_ns/1e9)\n'
    printf 'raw.bundle %s\n' "$out_rel"
} > "$b/benchmark.txt" || die 5 "cannot write benchmark.txt"

( cd "$repo" &&
    sha256sum perf/run.sh perf/analyze.awk \
        Zigolean/ReleaseFast/Benchmark/run.sh Zigolean/ReleaseFast/Benchmark/rate.awk ) \
    > "$b/sources.sha256" || die 5 "cannot write sources.sha256"

( cd "$repo" &&
    find "$out_rel" -type f ! -path "$out_rel/benchmark/raw-bundle.sha256" -print0 |
    LC_ALL=C sort -z | xargs -0 -r sha256sum ) > "$b/raw-bundle.sha256" ||
    die 5 "cannot write raw-bundle.sha256"

printf '\nbenchmark: %s/benchmark\n' "$out_rel"
printf 'rates: %s/benchmark/rates-fast.tsv %s/benchmark/rates-safe.tsv\n' \
    "$out_rel" "$out_rel"
exit 0
