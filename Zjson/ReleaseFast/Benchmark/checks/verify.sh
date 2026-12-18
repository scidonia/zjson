#!/usr/bin/env bash
# Verify the ReleaseFast walk benchmark record against the repository.
#
#   bash Zjson/ReleaseFast/Benchmark/checks/verify.sh
#   bash Zjson/ReleaseFast/Benchmark/checks/verify.sh --controls
#
# This check needs the repository only: no pinned tree, no Zig, no network,
# no harness run.  It re-derives the summary and both rate tables from the
# checked-in timing rows, checks the identity fields against
# source-verification/pin.env and SHA256SUMS, and refuses each named mutation
# of `expected/` with a named diagnostic.
#
# It proves the record's identity and that the summary and rates are the
# documented functions of the recorded rows.  It cannot recompute the built
# object hashes, re-measure the nanosecond values, or prove that the recorded
# ratios were physically measured; the raw capture bundle is the evidence for
# those layers.
#
# The historical prerequisites for the R7 record check live in the removed
# zigolean trees: `source-verification/pin.env` and `SHA256SUMS`, the `perf/`
# harness and analyzer (`perf/run.sh`, `perf/analyze.awk`, `perf/README.md`,
# `perf/expected/manifest.tsv`, `perf/expected/refusals.tsv`,
# `perf/expected/summary.tsv`) and
# `docs/planning/zigolean-json-performance-decision.md`.  The zjson checkout
# tracks the recorded `expected/` tables but not those artifacts, so the check
# reports the missing prerequisites and exits 2 instead of fabricating them;
# see `docs/RELEASE-VERIFICATION.md`.
#
# Exit: 0 every check passed; 1 one or more checks or controls failed; 2 a
# historical prerequisite is absent or an argument is invalid.
#
# Internal options, used by the control matrix and not part of the advertised
# route: `--expected DIR` checks another directory, `--controls` runs only the
# mutation matrix.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
bench=$(cd "$here/.." && pwd)
repo=$(cd "$bench/../../.." && pwd)
exp=$bench/expected
sums=$repo/source-verification/SHA256SUMS
pin=$repo/source-verification/pin.env
record=$bench/RECORD.md
self=$here/$(basename "$0")

# The historical T4 host digest and capture date, recorded in perf/README.md
# and historical.tsv.  This run must not share the host digest.
hist_digest=4259977f5439ce253f718aa9bf5af713d3f9e31045caf36532e9dae2c293bb1f
hist_date=2026-12-04

controls_only=0
expected_override=0
while [ "$#" -gt 0 ]; do
    case $1 in
        --expected)
            [ "$#" -ge 2 ] || { printf 'verify: --expected needs a directory\n' >&2; exit 2; }
            exp=$2
            expected_override=1
            shift
            ;;
        --controls) controls_only=1 ;;
        -h|--help)
            printf 'usage: verify.sh [--controls] [--expected DIR]\n' >&2
            exit 0
            ;;
        *)
            printf 'verify: unknown argument %s\n' "$1" >&2
            exit 2
            ;;
    esac
    shift
done

historical_prereqs=(
    source-verification/pin.env
    source-verification/SHA256SUMS
    perf/run.sh
    perf/analyze.awk
    perf/README.md
    perf/expected/manifest.tsv
    perf/expected/refusals.tsv
    perf/expected/summary.tsv
    docs/planning/zigolean-json-performance-decision.md
)
missing=()
for p in "${historical_prereqs[@]}"; do
    [ -e "$repo/$p" ] || missing+=("$p")
done
if [ "${#missing[@]}" -gt 0 ]; then
    printf 'verify: blocked: the R7 walk benchmark check requires historical artifacts absent from the zjson checkout:\n' >&2
    printf '  - %s\n' "${missing[@]}" >&2
    printf 'verify: the tracked expected/ record is retained; no historical artifact was fabricated\n' >&2
    exit 2
fi

fails=0
fail() {
    printf 'verify: %s\n' "$*" >&2
    fails=$((fails + 1))
}

meta() { awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$exp/metadata.txt"; }
bf() { awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$exp/benchmark.txt"; }
is64() { printf '%s' "$1" | grep -Eq '^[0-9a-f]{64}$'; }

if [ ! -f "$pin" ]; then
    printf 'verify: missing source-verification/pin.env\n' >&2
    exit 1
fi
# shellcheck source=../../../../source-verification/pin.env
. "$pin"

# --- 1. required files and the frozen producer scripts ---------------------

required=(
    metadata.txt benchmark.txt summary.tsv
    timings-fast.tsv timings-safe.tsv
    rates-fast.tsv rates-safe.tsv
    manifest.tsv refusals.tsv historical.tsv
    quiescence.txt sources.sha256 raw-bundle.sha256
)
missing=0
for f in "${required[@]}"; do
    if [ ! -f "$exp/$f" ]; then
        fail "missing expected/$f"
        missing=1
    fi
done
if [ "$missing" = 1 ]; then
    printf 'verify: %d failure(s)\n' "$fails" >&2
    exit 1
fi

( cd "$repo" && sha256sum --check --strict "$exp/sources.sha256" ) >/dev/null 2>&1 ||
    fail "sources.sha256 does not verify against the repository"
listed=$(awk 'NF == 2 { print $2 }' "$exp/sources.sha256" | LC_ALL=C sort | paste -sd, -)
[ "$listed" = "Zigolean/ReleaseFast/Benchmark/rate.awk,Zigolean/ReleaseFast/Benchmark/run.sh,perf/analyze.awk,perf/run.sh" ] ||
    fail "sources.sha256 does not name exactly the four producer paths"

# --- 2. identity against the pin ------------------------------------------

[ "$(meta item)" = "T4" ] ||
    fail "metadata.txt item is not the harness's own T4 label"
[ "$(meta source.repo)" = "$LEAN_LLVM_REPO" ] ||
    fail "metadata.txt source.repo is not the pinned repository"
[ "$(meta source.branch)" = "$LEAN_LLVM_BRANCH" ] ||
    fail "metadata.txt source.branch is not $LEAN_LLVM_BRANCH"
[ "$(meta source.commit)" = "$LEAN_LLVM_COMMIT" ] ||
    fail "metadata.txt source.commit is not $LEAN_LLVM_COMMIT"
[ "$(meta source.path_env)" = "LEAN_LLVM_SRC" ] ||
    fail "metadata.txt source.path_env is not LEAN_LLVM_SRC"
case $(meta source.extract) in
    ""|*/*) fail "metadata.txt source.extract is not a pinned-tree basename" ;;
esac
[ "$(meta zig.path)" = "$ZIG_DEFAULT" ] || fail "metadata.txt zig.path is not the pinned store path"
[ "$(meta zig.version)" = "$ZIG_VERSION" ] || fail "metadata.txt zig.version is not $ZIG_VERSION"
[ "$(meta zig.target)" = "$ZIG_TARGET" ] || fail "metadata.txt zig.target is not $ZIG_TARGET"
[ "$(meta zig.cpu)" = "$ZIG_MCPU" ] || fail "metadata.txt zig.cpu is not $ZIG_MCPU"
[ "$(meta lane)" = "matched" ] || fail "metadata.txt lane is not matched"
[ "$(meta flat_validate)" = "1" ] || fail "metadata.txt flat_validate is not 1"
[ "$(meta staging_flags)" = "-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1" ] ||
    fail "metadata.txt staging_flags is not the matched staging set"
[ "$(meta c.flags)" = "-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json" ] ||
    fail "metadata.txt c.flags is not the recorded C object recipe"
case $(meta adapter.flags) in
    *-DTAPE_ABI_ZIG=1*) ;;
    *) fail "metadata.txt adapter.flags lacks -DTAPE_ABI_ZIG=1" ;;
esac
case $(meta adapter.flags) in
    *-I\ kernel/json*) ;;
    *) fail "metadata.txt adapter.flags lacks -I kernel/json" ;;
esac
[ "$(meta capture.rounds)" = "5" ] || fail "metadata.txt capture.rounds is not 5"
[ "$(meta capture.reps)" = "21" ] || fail "metadata.txt capture.reps is not 21"
[ "$(meta capture.cpu)" = "0" ] || fail "metadata.txt capture.cpu is not 0"
[ "$(meta capture.warmups)" = "1" ] || fail "metadata.txt capture.warmups is not 1"
[ "$(meta corpus.valid)" = "10" ] || fail "metadata.txt corpus.valid is not 10"
[ "$(meta corpus.refusals)" = "18" ] || fail "metadata.txt corpus.refusals is not 18"
[ "$(meta behavior.diff_driver.rows)" = "188" ] ||
    fail "metadata.txt behavior.diff_driver.rows is not 188"
[ "$(meta behavior.diff_driver.documents)" = "188" ] ||
    fail "metadata.txt behavior.diff_driver.documents is not 188"
[ "$(meta behavior.diff_driver.divergences)" = "0" ] ||
    fail "metadata.txt behavior.diff_driver.divergences is not 0"
case $(meta behavior.differential_sh.skip) in
    no-python3|no-git-head) ;;
    *) fail "metadata.txt behavior.differential_sh.skip is not a recorded archive-tree skip" ;;
esac

[ "$(bf item)" = "ReleaseFast walk and end-to-end benchmark" ] ||
    fail "benchmark.txt item is not the release-benchmark title"
[ "$(bf record)" = "Zigolean/ReleaseFast/Benchmark/RECORD.md" ] ||
    fail "benchmark.txt record does not name the record path"
[ "$(bf harness)" = "perf/run.sh" ] || fail "benchmark.txt harness is not perf/run.sh"
[ "$(bf lane)" = "matched-walk" ] || fail "benchmark.txt lane is not matched-walk"
[ "$(bf variants)" = "ReleaseFast,ReleaseSafe" ] ||
    fail "benchmark.txt variants is not ReleaseFast,ReleaseSafe"
raw=$(bf raw.bundle)
case $raw in
    perf/out/*) ;;
    *) fail "benchmark.txt raw.bundle is not under perf/out/" ;;
esac
run_command=$(meta run.command)
case $run_command in
    *Zigolean/ReleaseFast/Benchmark/run.sh*) ;;
    *) fail "metadata.txt run.command does not name the wrapper invocation" ;;
esac
case $run_command in
    *"$raw"*) ;;
    *) fail "metadata.txt run.command does not name the captured bundle" ;;
esac

# --- 3. source hashes against the repository -------------------------------

declare -A sums_of=()
while read -r h p; do
    [ -n "$h" ] && [ -n "${p:-}" ] && sums_of[$p]=$h
done < "$sums"

archive_recorded=$(awk '$1 == "source.pin.archive.recorded_sha256" { print $2; exit }' \
    "$repo/Zjson/ReleaseFast/Differential/expected/metadata.txt")
[ -n "$archive_recorded" ] ||
    fail "the repository carries no recorded R1 archive value"
[ "$(meta source.archive.sha256)" = "$archive_recorded" ] ||
    fail "metadata.txt source.archive.sha256 is not the repository's recorded R1 archive"
is64 "$(meta source.archive.sha256)" || fail "metadata.txt source.archive.sha256 is not 64-hex"
[ "$(meta source.sha256sums.sha256)" = "$(sha256sum "$sums" | cut -d' ' -f1)" ] ||
    fail "metadata.txt source.sha256sums.sha256 does not hash SHA256SUMS"
for pair in \
    "source.walk.sha256 kernel/json/zig/walk.zig" \
    "source.walk_matched.sha256 kernel/json/zig/walk_matched.zig" \
    "source.c_helpers.sha256 kernel/json/zig/c_helpers.c" \
    "source.tape_flat.sha256 kernel/json/tape_flat.c" \
    "source.tape_abi.sha256 kernel/json/tape_abi.c" \
    "source.build_sh.sha256 kernel/json/zig/build.sh"; do
    set -- $pair
    [ "$(meta "$1")" = "${sums_of[$2]:-}" ] ||
        fail "metadata.txt $1 is not the SHA256SUMS hash of $2"
done

# --- 4. host identity ------------------------------------------------------

u=$(meta host.uname)
c=$(meta host.cpu_model)
n=$(meta host.nproc)
for v in "$u" "$c" "$n" "$(meta host.worker)"; do
    [ -n "$v" ] || fail "metadata.txt host identity is incomplete"
done
[ "$(meta host.digest)" = "$(printf '%s\n%s\n%s\n' "$u" "$c" "$n" | sha256sum | cut -d' ' -f1)" ] ||
    fail "metadata.txt host.digest does not hash the recorded host identity"
is64 "$(meta host.digest)" || fail "metadata.txt host.digest is not 64-hex"
[ "$(meta host.digest)" != "$hist_digest" ] ||
    fail "metadata.txt host.digest equals the historical T4 host digest"

# --- 5. no machine-local path in the record's data ------------------------

for f in metadata.txt benchmark.txt quiescence.txt timings-fast.tsv timings-safe.tsv; do
    if grep -Eq '(^|[[:space:]])/(tmp|home)/' "$exp/$f"; then
        fail "$f carries a machine-local path"
    fi
done

# --- 6. corpus tables ------------------------------------------------------

[ "$(sha256sum "$exp/manifest.tsv" | cut -d' ' -f1)" = "$(meta corpus.manifest.sha256)" ] ||
    fail "manifest.tsv does not hash to corpus.manifest.sha256"
[ "$(sha256sum "$exp/refusals.tsv" | cut -d' ' -f1)" = "$(meta corpus.refusals.sha256)" ] ||
    fail "refusals.tsv does not hash to corpus.refusals.sha256"
cmp -s "$exp/manifest.tsv" "$repo/perf/expected/manifest.tsv" ||
    fail "manifest.tsv is not byte-identical to perf/expected/manifest.tsv"
cmp -s "$exp/refusals.tsv" "$repo/perf/expected/refusals.tsv" ||
    fail "refusals.tsv is not byte-identical to perf/expected/refusals.tsv"
[ "$(awk 'NR > 1 && NF { n++ } END { print n + 0 }' "$exp/manifest.tsv")" = "10" ] ||
    fail "manifest.tsv does not carry ten document rows"
[ "$(awk 'NR > 1 && NF { n++ } END { print n + 0 }' "$exp/refusals.tsv")" = "18" ] ||
    fail "refusals.tsv does not carry eighteen document rows"
[ -z "$(awk 'NR > 1 && NF { print $1 }' "$exp/manifest.tsv" | sort | uniq -d)" ] ||
    fail "manifest.tsv repeats a document name"
[ -z "$(awk 'NR > 1 && NF { print $1 }' "$exp/refusals.tsv" | sort | uniq -d)" ] ||
    fail "refusals.tsv repeats a document name"

# --- 7. timings hygiene ----------------------------------------------------

[ "$(grep -c '^MODE' "$exp/summary.tsv" || true)" = "2" ] ||
    fail "summary.tsv does not carry exactly two MODE blocks"
[ "$(awk '$1 == "MODE" { print $2 }' "$exp/summary.tsv" | paste -sd, -)" = "fast,safe" ] ||
    fail "summary.tsv mode blocks are not fast,safe in that order"

for arm in fast safe; do
    tf=$exp/timings-$arm.tsv
    if grep -Eq $'^PROV\t(archive|driver|driver_obj|extra_objs|corpus_manifest|refusals_manifest|cc_path|leanc_path|lake_path|lean_path|python3_path|taskset_path|flock_path|nm_path|kernel_flags|adapter_flags)=' "$tf"; then
        fail "timings-$arm.tsv retains a path-valued PROV row"
    fi
    if grep -q '/tmp/' "$tf" || grep -q '/home/' "$tf"; then
        fail "timings-$arm.tsv carries a machine-local path"
    fi
    grep -qx $'PROV\trounds=5' "$tf" || fail "timings-$arm.tsv does not record rounds=5"
    grep -qx $'PROV\treps=21' "$tf" || fail "timings-$arm.tsv does not record reps=21"

    problems=$(awk -F'\t' -v man="$exp/manifest.tsv" -v ref="$exp/refusals.tsv" '
        BEGIN {
            while ((getline l < man) > 0) {
                split(l, f, "\t")
                if (f[1] != "name" && f[1] != "") valid[f[1]] = 1
            }
            close(man)
            while ((getline l < ref) > 0) {
                split(l, f, "\t")
                if (f[1] != "name" && f[1] != "") refd[f[1]] = 1
            }
            close(ref)
        }
        $1 == "SAMPLE" { badrow = 1 }
        $1 == "PAIR" {
            d = $2; sub(/^doc=/, "", d)
            if ($3 != "a=walk-zig" || $4 != "b=walk-flat") badrow = 1
            if (d in valid) pv[d]++
            else if (d in refd) pr[d]++
            else extra[d] = 1
        }
        $1 == "ROW" {
            d = $2; sub(/^doc=/, "", d)
            a = $3; sub(/^arm=/, "", a)
            if (a != "walk-flat" && a != "walk-zig") badrow = 1
            else if (d in valid) rw[d, a]++
        }
        END {
            if (badrow) print "a row the filter must have dropped"
            for (d in valid) {
                if ((pv[d] + 0) != 1) print "valid PAIR count " pv[d] " for " d
                if ((rw[d, "walk-flat"] + 0) != 1) print "walk-flat ROW count " rw[d, "walk-flat"] " for " d
                if ((rw[d, "walk-zig"] + 0) != 1) print "walk-zig ROW count " rw[d, "walk-zig"] " for " d
            }
            for (d in refd)
                if ((pr[d] + 0) != 1) print "refusal PAIR count " pr[d] " for " d
            for (d in extra) print "PAIR for a document outside the corpus: " d
        }
    ' "$tf")
    if [ -n "$problems" ]; then
        fail "timings-$arm.tsv row sets: $(printf '%s' "$problems" | paste -sd ';' -)"
    fi

    rounds=$(awk -F'\t' '
        $1 == "ROUND" {
            l = s = c = ""
            for (i = 2; i <= NF; i++) {
                if ($i ~ /^load1=/) l = substr($i, 7)
                else if ($i ~ /^steal_ticks=/) s = substr($i, 13)
                else if ($i ~ /^cpu_ticks=/) c = substr($i, 11)
            }
            if (l == "" || l !~ /^[0-9]+(\.[0-9]+)?$/ || l + 0 > 1.00)
                print "load1 " l
            if (s == "" || s !~ /^[0-9]+$/ || s + 0 != 0)
                print "steal_ticks " s
            if (c == "" || c !~ /^[0-9]+$/)
                print "cpu_ticks " c
            n++
        }
        END { if (n == 0) print "no ROUND rows" }
    ' "$tf")
    if [ -n "$rounds" ]; then
        fail "timings-$arm.tsv quiescence rows: $(printf '%s' "$rounds" | paste -sd ';' -)"
    fi
done

# --- 8. summary is the analysis of the recorded rows -----------------------

for arm in fast safe; do
    derived=$(awk -f "$repo/perf/analyze.awk" -v mode="$arm" \
        -v manifest="$exp/manifest.tsv" \
        -v refusals_file="$exp/refusals.tsv" \
        "$exp/timings-$arm.tsv" 2>/dev/null)
    rc=$?
    if [ "$rc" != 0 ]; then
        fail "perf/analyze.awk failed on timings-$arm.tsv"
        continue
    fi
    block=$(awk -v m="$arm" '
        $1 == "MODE" { on = ($2 == m); if (on) print; next }
        on { print }
    ' "$exp/summary.tsv")
    if [ "$derived" != "$block" ]; then
        fail "summary.tsv $arm block is not the analysis of timings-$arm.tsv"
    fi
done

# --- 9. rates are the derivation of the recorded rows ----------------------

for arm in fast safe; do
    derived=$(awk -f "$bench/rate.awk" -v mode="$arm" "$exp/timings-$arm.tsv" 2>/dev/null)
    rc=$?
    if [ "$rc" != 0 ]; then
        fail "rate.awk failed on timings-$arm.tsv"
        continue
    fi
    if [ "$derived" != "$(cat "$exp/rates-$arm.tsv")" ]; then
        fail "rates-$arm.tsv is not the derivation of timings-$arm.tsv"
    fi
done

# --- 10. historical labels and provenance ----------------------------------

badstatus=$(awk -F'\t' 'NR > 1 && NF && $7 != "historical-not-reproduced" { print $1; exit }' \
    "$exp/historical.tsv")
[ -z "$badstatus" ] ||
    fail "historical.tsv marks $badstatus with a status other than historical-not-reproduced"
for lit in \
    'simdjson 5.0.5' 'yyjson 0.13.0' 'simdjson 4.6.11' \
    'f01a4a0' 'fe46400' '6d385eb4' '1a0fde61' '34e0f62a' \
    '5f515f88' 'a70d5f01' '890bda80' "$hist_digest" "$hist_date"; do
    grep -qF -- "$lit" "$exp/historical.tsv" ||
        fail "historical.tsv lacks the recorded literal $lit"
done
while IFS=$'\t' read -r figure value unit variant host date status source provenance; do
    [ -n "$figure" ] || continue
    case $source in
        pinned-tree:docs/*)
            page=${source#pinned-tree:}
            case $provenance in
                *"$page"*) ;;
                *) fail "historical.tsv $figure provenance does not name its page $page" ;;
            esac
            case $provenance in
                *89250da*) ;;
                *) fail "historical.tsv $figure provenance lacks the pinned commit 89250da" ;;
            esac
            case $page in
                docs/json-competitor-remeasure.md) base=f01a4a0 ;;
                docs/json-cross-library-result.md) base=fe46400 ;;
                *)
                    base=
                    fail "historical.tsv $figure names an unrecorded pinned page $page"
                    ;;
            esac
            if [ -n "$base" ]; then
                case $provenance in
                    *"$base"*) ;;
                    *) fail "historical.tsv $figure provenance lacks its base $base" ;;
                esac
            fi
            case $provenance in
                *890bda80*) ;;
                *) fail "historical.tsv $figure provenance lacks the corpus prefix 890bda80" ;;
            esac
            case $page in
                docs/json-competitor-remeasure.md)
                    case $provenance in
                        *"median of two six-round sessions"*) ;;
                        *) fail "historical.tsv $figure provenance lacks the two-session median statement" ;;
                    esac
                    ;;
                docs/json-cross-library-result.md)
                    case $provenance in
                        *"EPYC 9B45 8 vCPU"*) ;;
                        *) fail "historical.tsv $figure provenance lacks the cross-library host" ;;
                    esac
                    ;;
            esac
            case $provenance in
                *"not reproduced"*) ;;
                *) fail "historical.tsv $figure provenance lacks the not-reproduced statement" ;;
            esac
            ;;
        pinned-tree:kernel/json/bench/paired.sh)
            case $provenance in
                *89250da*) ;;
                *) fail "historical.tsv $figure provenance lacks the pinned commit 89250da" ;;
            esac
            case $provenance in
                *"not run"*) ;;
                *) fail "historical.tsv $figure provenance lacks the not-run statement" ;;
            esac
            ;;
        pinned-tree:*)
            fail "historical.tsv $figure names an unrecorded pinned-tree source $source"
            ;;
        *)
            path=${source%%:*}
            if [ ! -f "$repo/$path" ]; then
                fail "historical.tsv $figure source $path does not exist"
            elif ! grep -qF -- "$value" "$repo/$path"; then
                fail "historical.tsv $figure value $value does not appear in $path"
            fi
            ;;
    esac
done < <(awk 'NR > 1 && NF' "$exp/historical.tsv")

# --- 11. quiet gate record -------------------------------------------------

[ "$(awk '$1 == "verdict" { print $2; exit }' "$exp/quiescence.txt")" = "passed" ] ||
    fail "quiescence.txt verdict is not passed"
ql=$(awk '$1 == "load1" { print $2; exit }' "$exp/quiescence.txt")
if [ -z "$ql" ] || ! awk -v l="$ql" 'BEGIN { exit !(l + 0 <= 1.00) }'; then
    fail "quiescence.txt load1 is above 1.00"
fi
[ "$(awk '$1 == "builds" { print $2; exit }' "$exp/quiescence.txt")" = "none" ] ||
    fail "quiescence.txt records a build process"
[ "$(awk '$1 == "nproc" { print $2; exit }' "$exp/quiescence.txt")" = "$(meta host.nproc)" ] ||
    fail "quiescence.txt nproc does not equal metadata.txt host.nproc"

# --- 12. raw bundle listing ------------------------------------------------

if ! awk -v pre="$raw" -F'  ' '
    NF == 2 && $1 ~ /^[0-9a-f]+$/ {
        if (length($1) != 64) bad = 1
        if (index($2, pre "/") != 1) bad = 1
        n++
        next
    }
    { bad = 1 }
    END {
        if (n == 0) bad = 1
        exit bad ? 1 : 0
    }
' "$exp/raw-bundle.sha256"; then
    fail "raw-bundle.sha256 is not a sorted listing of perf/out/ paths with 64-hex hashes"
fi
for need in run.log metadata.txt summary.tsv fast/timings.tsv safe/timings.tsv; do
    awk -v want="$raw/$need" -F'  ' '$2 == want { found = 1 } END { exit !found }' \
        "$exp/raw-bundle.sha256" ||
        fail "raw-bundle.sha256 does not list $need"
done

# --- 13. the exact non-claim sentences -------------------------------------

for phrase in \
    'no Zig-through-public-Lean-entry ratio is claimed' \
    'the only available comparison is the existing C harness, not the Zig entry' \
    'the reported ratios are harness walk-arm measurements, not a Zig-versus-C entry result' \
    'no fresh simdjson or yyjson comparison is claimed' \
    'the recorded competitor figures compare the Lean-LLVM producer, not the Zig walk' \
    'no deployment or default-route result is claimed'; do
    grep -qF -- "$phrase" "$record" || fail "RECORD.md lacks the non-claim: $phrase"
done

# --- 14. no tracked change outside the record ------------------------------

if git -C "$repo" rev-parse --git-dir >/dev/null 2>&1; then
    git -C "$repo" diff --exit-code --quiet -- perf ||
        fail "perf/ is not byte-identical under git"
else
    printf 'verify: note: not a git checkout; skipped the perf/ diff check\n'
fi

# --- control matrix -------------------------------------------------------

control_identity() {
    local f=$1/metadata.txt
    awk 'BEGIN { done = 0 }
        $1 == "host.digest" && !done { print "host.digest 0000000000000000000000000000000000000000000000000000000000000000"; done = 1; next }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" &&
        grep -qE '^host\.digest 0{64}$' "$f"
}

control_ratio() {
    local f=$1/timings-fast.tsv
    awk 'BEGIN { done = 0 }
        $1 == "PAIR" && !done { sub(/ratio=[0-9.]+/, "ratio=9.999999"); done = 1 }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" &&
        grep -q 'ratio=9.999999' "$f"
}

control_rate() {
    local f=$1/timings-safe.tsv
    awk 'BEGIN { done = 0 }
        $1 == "ROW" && $3 == "arm=walk-zig" && !done { sub(/median_ns=[0-9]+/, "median_ns=999999999"); done = 1 }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" &&
        grep -q 'median_ns=999999999' "$f"
}

control_corpus() {
    local f=$1/metadata.txt
    awk 'BEGIN { done = 0 }
        $1 == "corpus.manifest.sha256" && !done { print "corpus.manifest.sha256 0000000000000000000000000000000000000000000000000000000000000000"; done = 1; next }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" &&
        grep -qE '^corpus\.manifest\.sha256 0{64}$' "$f"
}

control_history() {
    local f=$1/historical.tsv
    awk 'BEGIN { done = 0 }
        NR > 1 && !done && index($0, "historical-not-reproduced") { sub(/historical-not-reproduced/, "reproduced"); done = 1 }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" &&
        grep -q $'\treproduced\t' "$f"
}

control_quiet() {
    local f=$1/timings-fast.tsv
    awk 'BEGIN { done = 0 }
        $1 == "ROUND" && !done { sub(/load1=[0-9.]+/, "load1=9.900"); done = 1 }
        { print }' "$f" > "$f.new" && mv "$f.new" "$f" &&
        grep -q 'load1=9.900' "$f"
}

controls_ok=0
controls_total=0
run_control() {
    local name=$1 marker=$2 mutator=$3
    local tmp out rc
    controls_total=$((controls_total + 1))
    tmp=$(mktemp -d) || { fail "control $name: cannot create a temporary directory"; return; }
    if ! cp -a "$exp/." "$tmp/"; then
        fail "control $name: cannot copy expected/"
        rm -rf "$tmp"
        return
    fi
    if ! "$mutator" "$tmp"; then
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

if [ "$expected_override" = 0 ]; then
    run_control identity host.digest control_identity
    run_control ratio "summary.tsv fast block is not the analysis" control_ratio
    run_control rate "rates-safe.tsv is not the derivation" control_rate
    run_control corpus corpus.manifest.sha256 control_corpus
    run_control history historical control_history
    run_control quiet load1 control_quiet
    printf 'controls: %d/%d refused as required\n' "$controls_ok" "$controls_total"
fi

if [ "$fails" -eq 0 ]; then
    if [ "$controls_only" = 0 ] && [ "$expected_override" = 0 ]; then
        printf 'verify: ok\n'
    fi
    exit 0
fi
printf 'verify: %d failure(s)\n' "$fails" >&2
exit 1
