#!/usr/bin/env bash
# Capture the V2 end-to-end measurement.
#
#   V1_ROOT=... CORPUS=... BASELINE_C=... PINNED_KERNEL=... \
#   V2_WORKER=... V2_ZONE=... V2_OUT=... \
#       bash Zigolean/ReleaseFast/Benchmark/e2e-run.sh --preflight
#
#   V1_ROOT=... CORPUS=... BASELINE_C=... PINNED_KERNEL=... \
#   V2_WORKER=... V2_ZONE=... V2_OUT=... \
#       bash Zigolean/ReleaseFast/Benchmark/e2e-run.sh --out "$V2_OUT"
#
# This is the exact recorded capture procedure for this item, not a general
# supported route: it requires the V1 tree built at the pinned revision, the
# frozen corpus at the recorded table hashes, the pinned kernel tree and the
# pinned toolchain on PATH.  It refuses by name when any precondition is
# absent.
#
# `--preflight` checks host identity, the quiet gate, the V1 executable and
# archives, the response file and its one-token substitution source, the six
# recorded objects, the corpus bytes and tables, the driver source, the frozen
# gates/cases files, and that --out lies outside the repository.  It builds and
# times nothing.
#
# `--out DIR` captures: quiet gate, the C route by the one-token substitution,
# the single Zig-linked in-process driver, the pre-run stamp, the equality gate
# for all 28 corpus documents, the process protocol for the ten valid
# documents, the in-process protocol for the same ten, and the frozen analysis.
# The candidate record is assembled under DIR/expected-v2; DIR is an absolute
# untracked directory outside the repository.
#
# Exit: 0 success; 2 setup/preflight/quiet refusal; 3 build; 4 capture,
# equality, protocol or ordering refusal; 5 analysis or assembly.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
bench=$(cd "$here" && pwd)
repo=$(cd "$bench/../../.." && pwd)

gates=$bench/e2e-gates.txt
cases=$bench/e2e-cases.tsv
manifest_tracked=$bench/expected/manifest.tsv
refusals_tracked=$bench/expected/refusals.tsv
analyzer=$bench/e2e-analyze.awk
launcher_src=$bench/e2e-launch.c

# Frozen identity of the measured lane.
EXE_SHA=69712c88bac30d37b48292d5bebaeffaade0c006ff809780b43216f1229e00b2
ZIG_ARCHIVE_SHA=7aa3cfa700177e32190c562ac5441052111b4e18d18c2b8a0d362fb2c194f9e9
V1_EXE_SHA=7c1ac599060422c81d804f4bd503630e045fcba02ae1844c401590411817306b
V1_ZIG_ARCHIVE_SHA=16ac36bed290e61c029407756f21688d00ea9cf7fcfba318aa90e9612a1067a3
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

OBJ_tape_native=854dbbf37873c985537bd67d660b876c50f3cf244a672355b3b5560047f106a9
OBJ_tape_abi=c50494e2f10262f985c9a5243bceb2fb4a1561fa3a976af57fa4074f026e0f8e
OBJ_tape_abi_zig=835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966
OBJ_tape_flat_zig=f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620
OBJ_c_helpers=0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5
OBJ_walk_fast=4369c7530fe58a09e808b4a2ba6c269008f82b42a6aef797c43b8d48b72710bc

ROUNDS=5
REPS=21
CPU=0
SETTLE=2

mode=
out=${V2_OUT:-}
V1_ROOT=${V1_ROOT:-}
CORPUS=${CORPUS:-}
BASELINE_C=${BASELINE_C:-}
PINNED_KERNEL=${PINNED_KERNEL:-}
V2_WORKER=${V2_WORKER:-}
V2_ZONE=${V2_ZONE:-asia-south1-a}

# `die CODE MESSAGE`: the diagnostic goes to stderr and, during a capture, to
# the saved original stderr so the terminal sees it even though the log owns
# fd 1/2.
die() {
    local code=$1
    shift
    printf 'e2e-run: %s\n' "$*" >&2
    if [ -n "${e2e_fd2_saved:-}" ]; then
        printf 'e2e-run: %s\n' "$*" >&"$e2e_fd2_saved" 2>/dev/null || true
    fi
    exit "$code"
}

while [ "$#" -gt 0 ]; do
    case $1 in
        --preflight) mode=preflight ;;
        --out)
            [ "$#" -ge 2 ] || die 2 "--out needs a directory"
            mode=run
            out=$2
            shift
            ;;
        -h|--help)
            printf 'usage: e2e-run.sh [--preflight | --out DIR]\n' >&2
            exit 0
            ;;
        *) die 2 "unknown argument $1" ;;
    esac
    shift
done
[ -n "$mode" ] || die 2 "choose --preflight or --out DIR"

# --- shared preconditions --------------------------------------------------

require_env() {
    [ -n "$V1_ROOT" ] || die 2 "V1_ROOT is not set"
    [ -d "$V1_ROOT" ] || die 2 "V1_ROOT is not a directory"
    [ -n "$CORPUS" ] || die 2 "CORPUS is not set"
    [ -d "$CORPUS" ] || die 2 "CORPUS is not a directory"
    [ -n "$BASELINE_C" ] || die 2 "BASELINE_C is not set"
    [ -f "$BASELINE_C" ] || die 2 "BASELINE_C is not a file"
    [ -n "$PINNED_KERNEL" ] || die 2 "PINNED_KERNEL is not set"
    [ -d "$PINNED_KERNEL/kernel/json" ] || die 2 "PINNED_KERNEL lacks kernel/json"
    [ -n "$V2_WORKER" ] || die 2 "V2_WORKER is not set"
    [ -n "$V2_ZONE" ] || die 2 "V2_ZONE is not set"
}

check_out() {
    [ -n "$out" ] || die 2 "--out or V2_OUT is required"
    case $out in
        /*) ;;
        *) die 2 "--out must be absolute" ;;
    esac
    case $out in
        "$repo"|"$repo"/*) die 2 "--out lies inside the repository" ;;
    esac
}

# --- host, quiet gate and tool identity -----------------------------------

host_identity() {
    host_uname=$(uname -srm)
    host_cpu=$(lscpu 2>/dev/null |
        sed -n 's/^Model name:[[:space:]]*//p' | head -1)
    host_nproc=$(nproc)
    [ -n "$host_uname" ] && [ -n "$host_cpu" ] && [ -n "$host_nproc" ] ||
        die 2 "cannot read the host identity"
    host_hostname=$(hostname)
    host_digest=$(printf '%s\n%s\n%s\n' "$host_uname" "$host_cpu" "$host_nproc" |
        sha256sum | cut -d' ' -f1)
    [ "$host_digest" = "$HOST_DIGEST" ] ||
        die 2 "host digest $host_digest is not the recorded $HOST_DIGEST"
}

quiet_gate() {
    q_load1=$(awk '{ print $1 }' /proc/loadavg 2>/dev/null || true)
    [ -n "$q_load1" ] || die 2 "cannot read /proc/loadavg"
    q_builds=$(ps -eo comm= 2>/dev/null |
        grep -xE 'lake|lean|leanc|zig|clang|gcc|cc1|cc1plus|ld|lld|as' |
        LC_ALL=C sort -u | paste -sd, - || true)
    [ -n "$q_builds" ] || q_builds=none
    q_verdict=passed
    awk -v l="$q_load1" 'BEGIN { exit !(l + 0 <= 1.00) }' || q_verdict=failed
    [ "$q_builds" = none ] || q_verdict=failed
    q_nproc=$host_nproc
}

tool_identity() {
    cc_version=$(cc --version 2>/dev/null | head -1)
    leanc_version=$(leanc --version 2>/dev/null | head -1)
    lean_version=$(lean --version 2>/dev/null | head -1)
    lake_version=$(lake --version 2>/dev/null | head -1)
    zig_version=$(zig version 2>/dev/null)
    taskset_version=$(taskset --version 2>/dev/null | head -1)
    awk_version=$(awk -W version 2>&1 | head -1)
    sha256sum_version=$(sha256sum --version 2>/dev/null | head -1)
    nm_version=$(nm --version 2>/dev/null | head -1)
    ar_version=$(ar --version 2>/dev/null | head -1)
    for v in "$cc_version" "$leanc_version" "$lean_version" "$lake_version" \
        "$zig_version" "$taskset_version" "$sha256sum_version" "$nm_version" \
        "$ar_version"; do
        [ -n "$v" ] || die 2 "cannot read a required tool's version"
    done
}

# --- V1 executable, archives, response file and objects --------------------

check_v1() {
    exe=$V1_ROOT/.lake/build/bin/zigolean-releasefast-entry-check
    zig_archive=$V1_ROOT/.lake/build/releasefast-public/libnative_tape_zig.a
    base_archive=$V1_ROOT/.lake/build/releasefast-public/libnative_tape_baseline.a
    for f in "$exe" "$zig_archive" "$base_archive"; do
        [ -f "$f" ] || die 2 "missing V1 artifact $f"
    done
    [ "$(sha256sum "$exe" | cut -d' ' -f1)" = "$EXE_SHA" ] ||
        die 2 "measured executable hash is not the rebuilt candidate $EXE_SHA"
    [ "$(sha256sum "$zig_archive" | cut -d' ' -f1)" = "$ZIG_ARCHIVE_SHA" ] ||
        die 2 "Zig archive hash is not $ZIG_ARCHIVE_SHA"
    [ "$(sha256sum "$base_archive" | cut -d' ' -f1)" = "$BASE_ARCHIVE_SHA" ] ||
        die 2 "baseline archive hash is not $BASE_ARCHIVE_SHA"
    [ "$(ar t "$zig_archive" | wc -l)" = 16 ] ||
        die 2 "the Zig archive does not carry 16 members"
    [ "$(ar t "$base_archive" | wc -l)" = 13 ] ||
        die 2 "the baseline archive does not carry 13 members"

    mapfile -t rsp_candidates < <(
        find "$V1_ROOT/.lake/build" -type f -name '*.rsp' \
            -exec grep -lF 'libnative_tape_zig.a' {} + 2>/dev/null | LC_ALL=C sort
    )
    [ "${#rsp_candidates[@]}" -eq 1 ] ||
        die 2 "expected exactly one response file naming the Zig archive"
    rsp=${rsp_candidates[0]}
    [ "$(sha256sum "$rsp" | cut -d' ' -f1)" = "$RESPONSE_SHA" ] ||
        die 2 "response file hash is not $RESPONSE_SHA"
    [ "$(wc -l < "$rsp")" = "$RESPONSE_LINES" ] ||
        die 2 "response file does not carry $RESPONSE_LINES lines"
    rsp_zig=$(grep -oF 'libnative_tape_zig.a' "$rsp" | wc -l)
    rsp_base=$(grep -oF 'libnative_tape_baseline.a' "$rsp" | wc -l)
    [ "$rsp_zig" = 1 ] && [ "$rsp_base" = 0 ] ||
        die 2 "response file does not name the Zig archive exactly once"
    if grep -qE '^-o$|^-o[^ ]' "$rsp"; then
        die 2 "response file carries an output flag"
    fi
}

check_driver() {
    [ "$(sha256sum "$BASELINE_C" | cut -d' ' -f1)" = "$DRIVER_SHA" ] ||
        die 2 "driver source hash is not $DRIVER_SHA"
    [ "$(sha256sum "$repo/source-verification/SHA256SUMS" | cut -d' ' -f1)" = "$SHA256SUMS_SHA" ] ||
        die 2 "source-verification/SHA256SUMS hash is not $SHA256SUMS_SHA"
}

# --- corpus and frozen declarations ---------------------------------------

verify_corpus() {
    corpus_manifest=$CORPUS/manifest.tsv
    corpus_refusals=$CORPUS/refusals/refusals.tsv
    [ -f "$corpus_manifest" ] || die 4 "CORPUS lacks manifest.tsv"
    [ -f "$corpus_refusals" ] || die 4 "CORPUS lacks refusals/refusals.tsv"
    [ "$(sha256sum "$corpus_manifest" | cut -d' ' -f1)" = "$MANIFEST_SHA" ] ||
        die 4 "corpus manifest hash is not $MANIFEST_SHA"
    [ "$(sha256sum "$corpus_refusals" | cut -d' ' -f1)" = "$REFUSALS_SHA" ] ||
        die 4 "corpus refusal table hash is not $REFUSALS_SHA"
    cmp -s "$corpus_manifest" "$manifest_tracked" ||
        die 4 "corpus manifest is not the tracked manifest"
    cmp -s "$corpus_refusals" "$refusals_tracked" ||
        die 4 "corpus refusal table is not the tracked table"
    [ "$(grep -c '' "$corpus_manifest")" -ge 11 ] ||
        die 4 "corpus manifest carries no ten document rows"

    # The valid documents: byte length and sha256 from the manifest.
    while read -r name bytes sha; do
            f=$CORPUS/$name
            [ -f "$f" ] || die 4 "missing valid document $name"
            [ "$(stat -c %s "$f")" = "$bytes" ] ||
                die 4 "valid document $name length differs from the manifest"
            [ "$(sha256sum "$f" | cut -d' ' -f1)" = "$sha" ] ||
                die 4 "valid document $name hash differs from the manifest"
        done < <(awk -F'\t' 'NR > 1 && NF { print $1, $2, $3 }' "$corpus_manifest")

    # Exactly the ten valid documents and exactly the eighteen refusals.
    valid_count=$(find "$CORPUS" -maxdepth 1 -type f -name '*.json' | wc -l)
    [ "$valid_count" = 10 ] || die 4 "corpus carries $valid_count valid documents"
    refusal_count=$(find "$CORPUS/refusals" -maxdepth 1 -type f -name '*.json' | wc -l)
    [ "$refusal_count" = 18 ] || die 4 "corpus carries $refusal_count refusal documents"
    while read -r name; do
        [ -f "$CORPUS/refusals/$name" ] || die 4 "missing refusal document $name"
    done < <(awk -F'\t' 'NR > 1 && NF { print $1 }' "$corpus_refusals")

    # The frozen case table: 28 data rows, valid then refusal, the declared
    # outcome mapping and the default limits.
    [ "$(awk -F'\t' 'NR > 1 && NF { n++ } END { print n + 0 }' "$cases")" = 28 ] ||
        die 4 "e2e-cases.tsv does not carry 28 rows"
    [ "$(awk -F'\t' 'NR > 1 && NF { print $1 }' "$cases" | sort | uniq -d)" = "" ] ||
        die 4 "e2e-cases.tsv repeats a document"
    diff -u \
        <(awk -F'\t' 'NR > 1 && NF { print $1 }' "$cases" |
            awk 'NR <= 10 { print }') \
        <(awk -F'\t' 'NR > 1 && NF { print $1 }' "$corpus_manifest") >/dev/null ||
        die 4 "e2e-cases.tsv valid rows are not the manifest order"
    diff -u \
        <(awk -F'\t' 'NR > 1 && NF { print $1 }' "$cases" |
            awk 'NR > 10 { print }') \
        <(awk -F'\t' 'NR > 1 && NF { print $1 }' "$corpus_refusals") >/dev/null ||
        die 4 "e2e-cases.tsv refusal rows are not the refusal-table order"
    awk -F'\t' 'NR > 1 && NF {
            if ($2 != "valid" && $2 != "refusal") { print "section " $2; exit 1 }
            if ($3 != "ok" && $3 != "invalid") { print "expected " $3; exit 1 }
            if ($4 != 1048576 || $5 != 128 || $6 != 1048576) {
                print "limits " $1; exit 1
            }
        }' "$cases" || die 4 "e2e-cases.tsv carries an unknown declaration"
    awk -F'\t' 'NR > 1 && NF && NR <= 11 && $3 != "ok" { print $1; exit 1 }' \
        "$cases" || die 4 "a valid document does not declare outcome ok"
    while IFS=$'\t' read -r name want; do
        got=$(awk -F'\t' -v n="$name" '$1 == n { print $2; exit }' "$corpus_refusals")
        case $got in
            accept) expect=ok ;;
            refuse|record) expect=invalid ;;
            *) die 4 "refusal table has an unknown expectation for $name" ;;
        esac
        [ "$want" = "$expect" ] ||
            die 4 "e2e-cases.tsv outcome for $name is not $expect"
    done < <(awk -F'\t' 'NR > 1 && NF && NR > 11 { print $1 "\t" $3 }' "$cases")
}

check_declarations() {
    [ -f "$gates" ] || die 2 "missing e2e-gates.txt"
    [ -f "$cases" ] || die 2 "missing e2e-cases.tsv"
    grep -qx 'item V2' "$gates" || die 2 "e2e-gates.txt lacks the item line"
    grep -qx 'declared.before capture' "$gates" ||
        die 2 "e2e-gates.txt lacks the before-capture declaration"
    grep -q '^walk.gate .*threshold_ppm=1100000 .*applies=corpus-median .*exceptions=named-and-permitted$' "$gates" ||
        die 2 "e2e-gates.txt walk gate is not the R7 1,100,000 ppm rule"
    grep -q '^e2e.gate .*threshold_ppm=1100000 .*applies=per-document-and-corpus-median$' "$gates" ||
        die 2 "e2e-gates.txt end-to-end gate is not the 1,100,000 ppm all-rows rule"
}

# --- one-row runner tables ------------------------------------------------

write_tables() {
    local name section expected pub tab
    mkdir -p "$out/tables" || die 5 "cannot create $out/tables"
    while IFS=$'\t' read -r name section expected _mi _md _mt; do
            pub=$out/tables/$name.public.tsv
            tab=$out/tables/$name.cases.tsv
            if [ "$section" = valid ]; then
                line=$(awk -F'\t' -v n="$name" -v dir="$CORPUS" '
                    $1 == n { printf "%s\t%s/%s\t%s\t%s\t%s\t%s\n", $1, dir, $1, "valid", "0", $2, $3; exit }
                ' "$manifest_tracked")
                [ -n "$line" ] || die 4 "manifest has no row for $name"
                printf 'name\tpath\tcls\tdepth\tbytes\tsha\n%s\n' "$line" > "$tab" ||
                    die 5 "cannot write $tab"
                printf 'name\tsource\tcoverage\toutcome\tmaxInput\tmaxDepth\tmaxTokens\n%s\t%s\tvalid\tok\t1048576\t128\t1048576\n' \
                    "$name" "$name" > "$pub" || die 5 "cannot write $pub"
            else
                f=$CORPUS/refusals/$name
                bytes=$(stat -c %s "$f") || die 4 "cannot stat $f"
                sha=$(sha256sum "$f" | cut -d' ' -f1) || die 4 "cannot hash $f"
                printf 'name\tpath\tcls\tdepth\tbytes\tsha\n%s\t%s\trefusal\t0\t%s\t%s\n' \
                    "$name" "$f" "$bytes" "$sha" > "$tab" || die 5 "cannot write $tab"
                printf 'name\tsource\tcoverage\toutcome\tmaxInput\tmaxDepth\tmaxTokens\n%s\t%s\trefusal\t%s\t1048576\t128\t1048576\n' \
                    "$name" "$name" "$expected" > "$pub" || die 5 "cannot write $pub"
            fi
        done < <(awk -F'\t' 'NR > 1 && NF { print }' "$cases")
}

row_field() {
    awk -F'\t' -v key="$2" '{
        for (i = 1; i <= NF; i++) {
            p = index($i, "=")
            if (p > 1 && substr($i, 1, p - 1) == key) {
                print substr($i, p + 1)
                exit
            }
        }
    }' "$1"
}

# --- capture body ---------------------------------------------------------

capture_body() {
    mkdir -p "$out" || { printf 'e2e-run: cannot create %s\n' "$out" >&2; exit 2; }
    [ -z "$(ls -A "$out")" ] ||
        die 2 "$out is not empty; choose a fresh --out"
    mkdir -p "$out/build" "$out/equality" "$out/samples" "$out/inproc" "$out/logs" ||
        die 2 "cannot create the capture subdirectories"

    exec 3>&1 4>&2
    e2e_fd2_saved=4
    exec >>"$out/run.log" 2>&1
    trap 'rc=$?; exec 1>&3 2>&4; if [ "$rc" -ne 0 ]; then tail -n 25 "$out/run.log" >&2; fi; exit "$rc"' EXIT

    printf 'e2e-run: capture start %s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"

    require_env
    host_identity
    quiet_gate
    if [ "$q_verdict" != passed ]; then
        die 2 "quiet gate failed: load1=$q_load1 builds=$q_builds"
    fi
    tool_identity
    check_v1
    check_driver
    check_declarations
    verify_corpus

    {
        printf 'verdict passed\n'
        printf 'load1 %s\n' "$q_load1"
        printf 'builds %s\n' "$q_builds"
        printf 'nproc %s\n' "$q_nproc"
        printf 'stamp.utc %s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
    } > "$out/quiescence.txt" || die 5 "cannot write quiescence.txt"

    # --- the C route: one response-file token substituted -------------------
    cp "$rsp" "$out/build/croute.rsp" || die 3 "cannot copy the response file"
    sed -i 's/libnative_tape_zig\.a/libnative_tape_baseline.a/' "$out/build/croute.rsp" ||
        die 3 "cannot substitute the archive token"
    sub_zig=$(grep -oF 'libnative_tape_zig.a' "$out/build/croute.rsp" | wc -l)
    sub_base=$(grep -oF 'libnative_tape_baseline.a' "$out/build/croute.rsp" | wc -l)
    [ "$sub_zig" = 0 ] && [ "$sub_base" = 1 ] ||
        die 3 "the substitution is not exactly one archive token"
    norm() {
        sed 's/libnative_tape_\(zig\|baseline\)\.a/libnative_tape_ARCHIVE.a/' "$1" |
            sha256sum | cut -d' ' -f1
    }
    [ "$(norm "$rsp")" = "$(norm "$out/build/croute.rsp")" ] ||
        die 3 "the response copy differs outside the archive token"
    { diff -u <(sed -n '1,$p' "$rsp") <(sed -n '1,$p' "$out/build/croute.rsp") || true; } \
        > "$out/build/rsp.diff"
    awk 'BEGIN { n = 0 } /^[+-][^+-]/ { n++ } END { exit !(n == 2) }' \
        "$out/build/rsp.diff" ||
        die 3 "the response copy changes more than one line"

    croute=$out/croute
    ( cd "$V1_ROOT" && cc -o "$croute" @"$out/build/croute.rsp" ) ||
        die 3 "linking the C route failed"
    [ "$(sha256sum "$exe" | cut -d' ' -f1)" = "$EXE_SHA" ] ||
        die 3 "the measured executable changed during the C-route link"
    croute_sha=$(sha256sum "$croute" | cut -d' ' -f1)

    # --- the single Zig-linked in-process driver ---------------------------
    read -ra leanc_cflags <<< "$(leanc --print-cflags)"
    inproc_bin=$out/baseline-zig
    leanc -O3 "${leanc_cflags[@]}" -I "$PINNED_KERNEL/kernel/json" \
        "$BASELINE_C" "$zig_archive" -o "$inproc_bin" ||
        die 3 "building the in-process driver failed"
    [ "$(sha256sum "$BASELINE_C" | cut -d' ' -f1)" = "$DRIVER_SHA" ] ||
        die 3 "the driver source changed during the build"
    inproc_sha=$(sha256sum "$inproc_bin" | cut -d' ' -f1)

    # --- object hashes, extracted from the linked archives ------------------
    mkdir -p "$out/build/objects" || die 3 "cannot create the object directory"
    for spec in \
        "tape_native::baseline" "tape_abi::baseline" "tape_abi_zig::zig" \
        "tape_flat_zig::zig" "c_helpers::zig" "walk_fast::zig"; do
        obj=${spec%%::*}
        src=${spec##*::}
        if [ "$src" = baseline ]; then archive=$base_archive; else archive=$zig_archive; fi
        ar p "$archive" "$obj.o" > "$out/build/objects/$obj.o" ||
            die 3 "cannot extract $obj.o from the $src archive"
    done
    object_field() {
        case $1 in
            tape_native) echo "$OBJ_tape_native" ;;
            tape_abi) echo "$OBJ_tape_abi" ;;
            tape_abi_zig) echo "$OBJ_tape_abi_zig" ;;
            tape_flat_zig) echo "$OBJ_tape_flat_zig" ;;
            c_helpers) echo "$OBJ_c_helpers" ;;
            walk_fast) echo "$OBJ_walk_fast" ;;
        esac
    }
    for obj in tape_native tape_abi tape_abi_zig tape_flat_zig c_helpers walk_fast; do
        got=$(sha256sum "$out/build/objects/$obj.o" | cut -d' ' -f1)
        [ "$got" = "$(object_field "$obj")" ] ||
            die 3 "object $obj hash $got is not the recorded value"
    done

    # --- symbol selection ---------------------------------------------------
    defined() { nm --defined-only "$1" 2>/dev/null | awk -v s="$2" '$NF == s { f = 1 } END { exit !f }'; }
    for sym in leanllvm_json_tape_flat_zig leanllvm_json_zig_walk_val_nopol \
        leanllvm_json_zig_walk_val_pol leanllvm_json_zig_walk_empty; do
        defined "$exe" "$sym" || die 3 "the release executable lacks $sym"
        if defined "$croute" "$sym"; then
            die 3 "the C route unexpectedly defines $sym"
        fi
    done
    defined "$croute" leanllvm_json_tape_native ||
        die 3 "the C route lacks leanllvm_json_tape_native"
    defined "$croute" leanllvm_json_tape ||
        die 3 "the C route lacks leanllvm_json_tape"

    # --- identity, metadata and the pre-run stamp ---------------------------
    {
        printf 'item V2\n'
        printf 'response.sha256 %s\n' "$RESPONSE_SHA"
        printf 'response.lines %s\n' "$RESPONSE_LINES"
        printf 'response.archive.zig.occurrences 1\n'
        printf 'response.archive.baseline.occurrences 0\n'
        printf 'response.output_flag absent\n'
        printf 'substitution.archive.zig.occurrences 0\n'
        printf 'substitution.archive.baseline.occurrences 1\n'
        printf 'substitution.normalised.sha256 %s\n' "$(norm "$out/build/croute.rsp")"
        printf 'substitution.diff.lines 1\n'
        printf 'archive.baseline.sha256 %s\n' "$BASE_ARCHIVE_SHA"
        printf 'archive.baseline.members 13\n'
        printf 'archive.zig.sha256 %s\n' "$ZIG_ARCHIVE_SHA"
        printf 'archive.zig.members 16\n'
        for obj in tape_native tape_abi tape_abi_zig tape_flat_zig c_helpers walk_fast; do
            printf 'object.%s.sha256 %s\n' "$obj" "$(object_field "$obj")"
        done
        printf 'croute.sha256 %s\n' "$croute_sha"
        printf 'symbol.release.leanllvm_json_tape_flat_zig defined\n'
        printf 'symbol.release.leanllvm_json_zig_walk_val_nopol defined\n'
        printf 'symbol.release.leanllvm_json_zig_walk_val_pol defined\n'
        printf 'symbol.release.leanllvm_json_zig_walk_empty defined\n'
        printf 'symbol.croute.leanllvm_json_tape_flat_zig absent\n'
        printf 'symbol.croute.leanllvm_json_zig_walk_val_nopol absent\n'
        printf 'symbol.croute.leanllvm_json_zig_walk_val_pol absent\n'
        printf 'symbol.croute.leanllvm_json_zig_walk_empty absent\n'
        printf 'symbol.croute.leanllvm_json_tape_native defined\n'
        printf 'symbol.croute.leanllvm_json_tape defined\n'
    } > "$out/identity.txt" || die 5 "cannot write identity.txt"

    gates_sha=$(sha256sum "$gates" | cut -d' ' -f1)
    cases_sha=$(sha256sum "$cases" | cut -d' ' -f1)
    timestamp=$(date -u +%Y-%m-%dT%H:%M:%SZ)
    {
        printf 'item V2\n'
        printf 'record Zigolean/ReleaseFast/Benchmark/RECORD-V2.md\n'
        printf 'module Zigolean/ReleaseFast/Public/Bench.lean\n'
        printf 'base.revision 87e66e1\n'
        printf 'host.worker %s\n' "$V2_WORKER"
        printf 'host.zone %s\n' "$V2_ZONE"
        printf 'host.hostname %s\n' "$host_hostname"
        printf 'host.uname %s\n' "$host_uname"
        printf 'host.cpu_model %s\n' "$host_cpu"
        printf 'host.nproc %s\n' "$host_nproc"
        printf 'host.digest %s\n' "$host_digest"
        printf 'capture.rounds %s\n' "$ROUNDS"
        printf 'capture.reps %s\n' "$REPS"
        printf 'capture.warmups 1\n'
        printf 'capture.cpu %s\n' "$CPU"
        printf 'capture.settle_seconds %s\n' "$SETTLE"
        printf 'capture.quiescence.pre load1_max=1.00 builds=none\n'
        printf 'capture.quiescence steal_ticks=0 running_max=2 load1=recorded sample=single-awk\n'
        printf 'capture.amendment pre-scoring-quiescence-steal-and-running\n'
        printf 'capture.running.probe consolidated-round-start\n'
        printf 'capture.aborted.outs v2-capture-2026-12-06,v2-capture-2026-12-06b,v2-capture-2026-12-06c,v2-capture-2026-12-06d,v2-capture-2026-12-06e,v2-capture-2026-12-06f,v2-capture-2026-12-06h,v2-capture-2026-12-06i,v2-capture-2026-12-06j,v2-capture-2026-12-06k,v2-capture-2026-12-06m\n' 
        printf 'capture.stdout /dev/null\n'
        printf 'corpus.valid 10\n'
        printf 'corpus.refusals 18\n'
        printf 'corpus.manifest.sha256 %s\n' "$MANIFEST_SHA"
        printf 'corpus.refusals.sha256 %s\n' "$REFUSALS_SHA"
        printf 'corpus.path_env CORPUS\n'
        printf 'source.pinned_tree.archive.sha256 %s\n' "$TREE_ARCHIVE_SHA"
        printf 'source.sha256sums.sha256 %s\n' "$SHA256SUMS_SHA"
        printf 'source.executable.path .lake/build/bin/zigolean-releasefast-entry-check\n'
        printf 'source.executable.sha256 %s\n' "$EXE_SHA"
        printf 'source.archive.zig.path .lake/build/releasefast-public/libnative_tape_zig.a\n'
        printf 'source.archive.zig.sha256 %s\n' "$ZIG_ARCHIVE_SHA"
        printf 'source.archive.baseline.path .lake/build/releasefast-public/libnative_tape_baseline.a\n'
        printf 'source.archive.baseline.sha256 %s\n' "$BASE_ARCHIVE_SHA"
        printf 'identity.v1.executable.sha256 %s\n' "$V1_EXE_SHA"
        printf 'identity.v1.archive.zig.sha256 %s\n' "$V1_ZIG_ARCHIVE_SHA"
        printf 'identity.v1.measured no\n'
        printf 'identity.measured.class rebuilt-release-candidate\n'
        printf 'identity.measured.executable.sha256 %s\n' "$EXE_SHA"
        printf 'identity.measured.archive.zig.sha256 %s\n' "$ZIG_ARCHIVE_SHA"
        printf 'identity.reconstitution rebuild-87e66e1-pinned-source-path\n'
        printf 'identity.reconstitution.worker %s\n' "$V2_WORKER"
        printf 'identity.reconstitution.path.dependence walk_fast.o-depends-on-source-path\n'
        printf 'identity.exact_reproduction.archive.zig.match yes\n'
        printf 'identity.exact_reproduction.walk_fast.sha256 %s\n' "$V1_WALK_FAST_SHA"
        printf 'identity.exact_reproduction.executable.sha256 %s\n' "$EXACT_REBUILD_EXE_SHA"
        printf 'source.response.sha256 %s\n' "$RESPONSE_SHA"
        printf 'source.response.lines %s\n' "$RESPONSE_LINES"
        printf 'source.substitution zig-to-baseline-one-token\n'
        printf 'source.croute.path croute\n'
        printf 'source.croute.sha256 %s\n' "$croute_sha"
        printf 'source.driver.path kernel/json/bench/baseline.c\n'
        printf 'source.driver.sha256 %s\n' "$DRIVER_SHA"
        printf 'source.driver_binary.path baseline-zig\n'
        printf 'source.driver_binary.sha256 %s\n' "$inproc_sha"
        printf 'limits.default 1048576,128,1048576\n'
        printf 'tool.cc %s\n' "$cc_version"
        printf 'tool.leanc %s\n' "$leanc_version"
        printf 'tool.lean %s\n' "$lean_version"
        printf 'tool.lake %s\n' "$lake_version"
        printf 'tool.zig %s\n' "$zig_version"
        printf 'tool.taskset %s\n' "$taskset_version"
        printf 'tool.awk %s\n' "$awk_version"
        printf 'tool.sha256sum %s\n' "$sha256sum_version"
        printf 'tool.nm %s\n' "$nm_version"
        printf 'tool.ar %s\n' "$ar_version"
        printf 'gates.sha256 %s\n' "$gates_sha"
        printf 'cases.sha256 %s\n' "$cases_sha"
        printf 'gates.path Zigolean/ReleaseFast/Benchmark/e2e-gates.txt\n'
        printf 'cases.path Zigolean/ReleaseFast/Benchmark/e2e-cases.tsv\n'
        printf 'run.command V1_ROOT=$V1_ROOT CORPUS=$CORPUS BASELINE_C=$BASELINE_C PINNED_KERNEL=$PINNED_KERNEL V2_WORKER=$V2_WORKER V2_ZONE=$V2_ZONE V2_OUT=$V2_OUT bash Zigolean/ReleaseFast/Benchmark/e2e-run.sh --out $V2_OUT\n'
        printf 'preflight.command V1_ROOT=$V1_ROOT CORPUS=$CORPUS BASELINE_C=$BASELINE_C PINNED_KERNEL=$PINNED_KERNEL V2_WORKER=$V2_WORKER V2_ZONE=$V2_ZONE V2_OUT=$V2_OUT bash Zigolean/ReleaseFast/Benchmark/e2e-run.sh --preflight\n'
        printf 'analyse.command awk -f Zigolean/ReleaseFast/Benchmark/e2e-analyze.awk -v mode=process -v manifest=$CORPUS/manifest.tsv -v refusals_file=$CORPUS/refusals/refusals.tsv -v equality_file=$V2_OUT/equality.tsv $V2_OUT/timings-process.tsv ; awk -f Zigolean/ReleaseFast/Benchmark/e2e-analyze.awk -v mode=inproc -v manifest=$CORPUS/manifest.tsv -v refusals_file=$CORPUS/refusals/refusals.tsv $V2_OUT/timings-inproc-zig.tsv\n'
        printf 'verify.command bash Zigolean/ReleaseFast/Benchmark/checks/verify-e2e.sh\n'
        printf 'build.command.croute cc -o $V2_OUT/croute @$V2_OUT/build/croute.rsp\n'
        printf 'build.command.inproc leanc -O3 $(leanc --print-cflags) -I $PINNED_KERNEL/kernel/json $BASELINE_C $V1_ROOT/.lake/build/releasefast-public/libnative_tape_zig.a -o $V2_OUT/baseline-zig\n'
        printf 'timestamp.utc %s\n' "$timestamp"
    } > "$out/metadata.txt" || die 5 "cannot write metadata.txt"

    {
        printf 'item V2\n'
        printf 'stamp.utc %s\n' "$timestamp"
        printf 'gates.sha256 %s\n' "$gates_sha"
        printf 'cases.sha256 %s\n' "$cases_sha"
        printf 'ordering gates-and-cases-stamped-before-first-timed-launch\n'
    } > "$out/pre-run.txt" || die 5 "cannot write pre-run.txt"

    write_tables

    # --- equality gate, all 28 documents -----------------------------------
    : > "$out/equality.tsv" || die 4 "cannot write equality.tsv"
    printf 'document\tsection\texpected\trow_bytes\trelease_sha256\tcroute_sha256\tidentical\tclass\tfirst_diff\tref_status\tnat_status\tref_count\tnat_count\tref_error\tnat_error\n' \
        >> "$out/equality.tsv"
    while IFS=$'\t' read -r name section expected _mi _md _mt; do
            pub=$out/tables/$name.public.tsv
            tab=$out/tables/$name.cases.tsv
            rel_row=$out/equality/$name.release.row
            cr_row=$out/equality/$name.croute.row
            PUBLIC_TABLE=$pub PUBLIC_CASES=$tab "$exe" > "$rel_row" 2> "$out/logs/$name.release.err" ||
                die 4 "release executable failed on $name"
            PUBLIC_TABLE=$pub PUBLIC_CASES=$tab "$croute" > "$cr_row" 2> "$out/logs/$name.croute.err" ||
                die 4 "C-route executable failed on $name"
            cmp -s "$rel_row" "$cr_row" ||
                die 4 "observation rows differ for $name"
            rclass=$(row_field "$rel_row" class)
            rdiff=$(row_field "$rel_row" first_diff)
            routcome=$(row_field "$rel_row" outcome)
            rstat=$(row_field "$rel_row" ref.status)
            nstat=$(row_field "$rel_row" nat.status)
            rerr=$(row_field "$rel_row" ref.error)
            nerr=$(row_field "$rel_row" nat.error)
            rcount=$(row_field "$rel_row" ref.count)
            ncount=$(row_field "$rel_row" nat.count)
            [ "$rclass" = agree ] || die 4 "$name is not class=agree"
            [ "$rdiff" = none ] || die 4 "$name has first_diff=$rdiff"
            [ "$routcome" = "$expected" ] ||
                die 4 "$name declares outcome=$routcome, want $expected"
            [ "$rstat" = "$expected" ] || die 4 "$name reference status is not $expected"
            [ "$nstat" = "$expected" ] || die 4 "$name native status is not $expected"
            [ "$rerr" = "$nerr" ] || die 4 "$name error text differs"
            [ "$rcount" = "$ncount" ] || die 4 "$name count differs"
            row_bytes=$(stat -c %s "$rel_row")
            rel_sha=$(sha256sum "$rel_row" | cut -d' ' -f1)
            cr_sha=$(sha256sum "$cr_row" | cut -d' ' -f1)
            printf '%s\t%s\t%s\t%s\t%s\t%s\t1\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
                "$name" "$section" "$expected" "$row_bytes" "$rel_sha" "$cr_sha" \
                "$rclass" "$rdiff" "$rstat" "$nstat" "$rcount" "$ncount" \
                "$rerr" "$nerr" >> "$out/equality.tsv"
        done < <(awk -F'\t' 'NR > 1 && NF { print }' "$cases")
    [ "$(grep -c '' "$out/equality.tsv")" = 29 ] ||
        die 4 "equality.tsv does not carry 28 document rows"

    # --- process protocol --------------------------------------------------
    valid_docs=$(awk -F'\t' 'NR > 1 && NF && $2 == "valid" { print $1 }' "$cases")
    stats() {
        awk -v want="$2" '
            { v[NR] = $1 + 0 }
            END {
                if (NR != want) {
                    printf "stats: %d samples, want %d\n", NR, want > "/dev/stderr"
                    exit 2
                }
                n = NR
                for (i = 1; i <= n; i++) a[i] = v[i]
                for (i = 2; i <= n; i++) {
                    x = a[i]; j = i - 1
                    while (j >= 1 && a[j] > x) { a[j + 1] = a[j]; j-- }
                    a[j + 1] = x
                }
                med = (n % 2 == 1) ? a[(n + 1) / 2] : int((a[n / 2] + a[n / 2 + 1]) / 2)
                for (i = 1; i <= n; i++) {
                    d = v[i] - med
                    dev[i] = d < 0 ? -d : d
                }
                for (i = 2; i <= n; i++) {
                    x = dev[i]; j = i - 1
                    while (j >= 1 && dev[j] > x) { dev[j + 1] = dev[j]; j-- }
                    dev[j + 1] = x
                }
                mad = (n % 2 == 1) ? dev[(n + 1) / 2] : int((dev[n / 2] + dev[n / 2 + 1]) / 2)
                p25 = int(25 * n / 100); if (p25 < 1) p25 = 1
                p75 = int(75 * n / 100); if (p75 > n) p75 = n
                printf "n=%d\tmedian_ns=%d\tp25_ns=%d\tp75_ns=%d\tmad_ns=%d\tmin_ns=%d\tmax_ns=%d\n", \
                    n, med, a[p25], a[p75], mad, a[1], a[n]
            }' "$1"
    }
    launch() {
        local arm=$1 exe_path=$2 pub=$3 tab=$4
        local line nsec rss
        line=$(PUBLIC_TABLE="$pub" PUBLIC_CASES="$tab" \
            "$launcher" taskset -c "$CPU" "$exe_path") ||
            die 4 "launch failed for arm $arm"
        nsec=$(printf '%s\n' "$line" | awk -F'\t' '
            { for (i = 1; i <= NF; i++) if ($i ~ /^nsec=/) { sub(/^nsec=/, "", $i); print $i } }')
        rss=$(printf '%s\n' "$line" | awk -F'\t' '
            { for (i = 1; i <= NF; i++) if ($i ~ /^maxrss_kib=/) { sub(/^maxrss_kib=/, "", $i); print $i } }')
        [ -n "$nsec" ] && [ -n "$rss" ] || die 4 "launcher returned no sample"
        last_nsec=$nsec
        last_rss=$rss
    }
    cc -O2 -o "$out/e2e-launch" "$launcher_src" ||
        die 3 "building the process launcher failed"
    launcher=$out/e2e-launch
    : > "$out/timings-process.tsv" || die 4 "cannot write timings-process.tsv"
    : > "$out/timings-process.raw.tsv" || die 4 "cannot write the raw process timings"

    for d in $valid_docs; do
        pub=$out/tables/$d.public.tsv
        tab=$out/tables/$d.cases.tsv
        for arm in release croute; do
            if [ "$arm" = release ]; then exe_path=$exe; else exe_path=$croute; fi
            launch "$arm" "$exe_path" "$pub" "$tab"
            printf 'PRE\tdoc=%s\tarm=%s\twarmup_nsec=%s\twarmup_maxrss_kib=%s\n' \
                "$d" "$arm" "$last_nsec" "$last_rss" >> "$out/timings-process.tsv"
        done
        for r in 0 1 2 3 4; do
            sleep "$SETTLE"
            read -r load_before rt_before steal_before total_before < <(
                awk 'BEGIN {
                        getline l < "/proc/loadavg"
                        split(l, q, " ")
                        print q[1], q[4]
                     }
                     /^cpu / {
                        s = 0
                        for (i = 2; i <= 11; i++) s += $i
                        print $9, s
                     }' /proc/stat)
            running_before=${rt_before%%/*}
            for i in $(seq 0 $((REPS - 1))); do
                p=$((r * REPS + i))
                if [ $((p % 2)) -eq 0 ]; then order="release croute"; else order="croute release"; fi
                for arm in $order; do
                    if [ "$arm" = release ]; then exe_path=$exe; else exe_path=$croute; fi
                    launch "$arm" "$exe_path" "$pub" "$tab"
                    printf '%s\t%s\n' "$last_nsec" "$last_rss" \
                        >> "$out/samples/$d.$arm.$r"
                    printf 'SAMPLE\tdoc=%s\tarm=%s\tround=%s\trep=%s\tns=%s\tmaxrss_kib=%s\n' \
                        "$d" "$arm" "$r" "$i" "$last_nsec" "$last_rss" \
                        >> "$out/timings-process.raw.tsv"
                done
            done
            read -r steal_after total_after < <(
                awk '/^cpu / { s = 0; for (i = 2; i <= 11; i++) s += $i; print $9, s }' /proc/stat)
            steal_delta=$((steal_after - steal_before))
            cpu_delta=$((total_after - total_before))
            [ "$running_before" -le 2 ] ||
                die 4 "round $r of $d saw $running_before runnable tasks"
            [ "$steal_delta" = 0 ] ||
                die 4 "round $r of $d recorded $steal_delta steal ticks"
            for arm in release croute; do
                st=$(stats "$out/samples/$d.$arm.$r" "$REPS") ||
                    die 5 "cannot summarise round $r of $d arm $arm"
                printf 'ROUND\tdoc=%s\tarm=%s\tround=%s\tload1=%s\tsteal_ticks=%s\tcpu_ticks=%s\trunning=%s\n' \
                    "$d" "$arm" "$r" "$load_before" "$steal_delta" "$cpu_delta" "$running_before" \
                    >> "$out/timings-process.tsv"
                printf 'ROUNDSTAT\tdoc=%s\tarm=%s\tround=%s\t%s\n' \
                    "$d" "$arm" "$r" "$st" >> "$out/timings-process.tsv"
            done
        done
        for arm in release croute; do
            : > "$out/samples/$d.$arm.pooled"
            for r in 0 1 2 3 4; do
                cat "$out/samples/$d.$arm.$r" >> "$out/samples/$d.$arm.pooled"
            done
            st=$(stats "$out/samples/$d.$arm.pooled" $((ROUNDS * REPS))) ||
                die 5 "cannot summarise the pooled rows of $d arm $arm"
            peak=$(awk '{ if ($2 + 0 > m) m = $2 + 0 } END { print m + 0 }' \
                "$out/samples/$d.$arm.pooled")
            bytes=$(awk -F'\t' -v n="$d" '$1 == n { print $2; exit }' "$manifest_tracked")
            printf 'ROW\tdoc=%s\tarm=%s\t%s\tpeak_rss_kib=%s\tbytes=%s\tstatus=0\n' \
                "$d" "$arm" "$st" "$peak" "$bytes" \
                >> "$out/timings-process.tsv"
        done
    done

    # --- in-process protocol ----------------------------------------------
    : > "$out/timings-inproc-zig.raw.tsv" || die 4 "cannot write the raw in-process timings"
    {
        printf 'PROV\tdriver.sha256=%s\n' "$DRIVER_SHA"
        printf 'PROV\tdriver.binary.sha256=%s\n' "$inproc_sha"
        printf 'PROV\tarchive.sha256=%s\n' "$ZIG_ARCHIVE_SHA"
        printf 'PROV\trounds=%s\n' "$ROUNDS"
        printf 'PROV\treps=%s\n' "$REPS"
        printf 'PROV\tcpu=%s\n' "$CPU"
        printf 'PROV\timage=zig-archive\n'
    } > "$out/timings-inproc-zig.tsv"
    first_arm=1
    for d in $valid_docs; do
        raw=$out/inproc/$d.raw
        sleep "$SETTLE"
        taskset -c "$CPU" "$inproc_bin" "$d" "$CORPUS/$d" "$ROUNDS" "$REPS" \
            > "$raw" 2> "$out/logs/$d.inproc.err" ||
            die 4 "the in-process driver failed on $d"
        cat "$raw" >> "$out/timings-inproc-zig.raw.tsv"
        awk -F'\t' -v d="$d" '
            $1 == "ROUND" {
                for (i = 2; i <= NF; i++) {
                    if ($i ~ /^load1=/) { l = substr($i, 7) }
                    if ($i ~ /^steal_ticks=/) { s = substr($i, 13) }
                    if ($i ~ /^cpu_ticks=/) { c = substr($i, 11) }
                    if ($i ~ /^loadavg=/) {
                        t = substr($i, 9)
                        n = split(t, a, " ")
                        for (j = 1; j <= n; j++)
                            if (a[j] ~ /^[0-9]+\/[0-9]+$/) { r = a[j]; sub(/\/.*/, "", r) }
                    }
                }
                if (l == "" || l !~ /^[0-9]+(\.[0-9]+)?$/) { print "load1 " l > "/dev/stderr"; exit 2 }
                if (s == "" || s + 0 != 0) { print "steal " s > "/dev/stderr"; exit 2 }
                if (c == "" || c !~ /^[0-9]+$/) { print "cpu " c > "/dev/stderr"; exit 2 }
                if (r == "" || r + 0 > 2) { print "running " r > "/dev/stderr"; exit 2 }
            }' "$raw" || die 4 "the in-process rounds for $d are not quiet"
        if [ "$first_arm" = 1 ]; then
            grep '^ARM' "$raw" >> "$out/timings-inproc-zig.tsv" ||
                die 4 "the driver emitted no ARM rows"
            first_arm=0
        fi
        awk -v d="$d" 'BEGIN { FS = OFS = "\t" }
            $1 == "ROUND" {
                r = ""
                t = $6
                sub(/^loadavg=/, "", t)
                n = split(t, a, " ")
                for (j = 1; j <= n; j++)
                    if (a[j] ~ /^[0-9]+\/[0-9]+$/) { r = a[j]; sub(/\/.*/, "", r) }
                print $1, "doc=" d, $2, $3, $4, $5, "running=" r
            }' "$raw" >> "$out/timings-inproc-zig.tsv"
        for a in walk-committed walk-flat native-entry walk-zig; do
            for r in 0 1 2 3 4; do
                vals=$out/samples/inproc.$d.$a.$r
                awk -v a="$a" -v r="$r" '
                    $1 == "SAMPLE" {
                        ar = ""; ro = ""; ns = ""
                        for (i = 2; i <= NF; i++) {
                            if ($i ~ /^arm=/) ar = substr($i, 5)
                            if ($i ~ /^round=/) ro = substr($i, 7)
                            if ($i ~ /^ns=/) ns = substr($i, 4)
                        }
                        if (ar == a && ro == r) print ns
                    }' "$raw" > "$vals"
                st=$(stats "$vals" "$REPS") ||
                    die 5 "cannot summarise in-process round $r of $d arm $a"
                printf 'ROUNDSTAT\tdoc=%s\tarm=%s\tround=%s\t%s\n' \
                    "$d" "$a" "$r" "$st" >> "$out/timings-inproc-zig.tsv"
            done
        done
        grep '^ROW' "$raw" >> "$out/timings-inproc-zig.tsv" ||
            die 4 "the driver emitted no ROW rows for $d"
        grep '^PAIR' "$raw" >> "$out/timings-inproc-zig.tsv" ||
            die 4 "the driver emitted no PAIR rows for $d"
    done

    # --- pre/post identity binding ----------------------------------------
    for pair in "$exe:$EXE_SHA" "$croute:$croute_sha" "$inproc_bin:$inproc_sha"; do
        file=${pair%%:*}
        want=${pair##*:}
        got=$(sha256sum "$file" | cut -d' ' -f1)
        [ "$got" = "$want" ] ||
            die 4 "identity changed during timing: $file $got != $want"
    done
    {
        printf 'item V2\n'
        printf 'stamp.utc %s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
        printf 'executable.pre.sha256 %s\n' "$EXE_SHA"
        printf 'executable.post.sha256 %s\n' "$(sha256sum "$exe" | cut -d' ' -f1)"
        printf 'croute.pre.sha256 %s\n' "$croute_sha"
        printf 'croute.post.sha256 %s\n' "$(sha256sum "$croute" | cut -d' ' -f1)"
        printf 'driver_binary.pre.sha256 %s\n' "$inproc_sha"
        printf 'driver_binary.post.sha256 %s\n' "$(sha256sum "$inproc_bin" | cut -d' ' -f1)"
        printf 'unchanged 1\n'
    } > "$out/post-run.txt" || die 5 "cannot write post-run.txt"

    # --- the frozen analysis ----------------------------------------------
    process_summary=$out/summary-process.tsv
    inproc_summary=$out/summary-inproc.tsv
    awk -f "$analyzer" -v mode=process \
        -v manifest="$corpus_manifest" -v refusals_file="$corpus_refusals" \
        -v equality_file="$out/equality.tsv" "$out/timings-process.tsv" \
        > "$process_summary" || die 5 "the process analysis failed"
    awk -f "$analyzer" -v mode=inproc \
        -v manifest="$corpus_manifest" -v refusals_file="$corpus_refusals" \
        "$out/timings-inproc-zig.tsv" > "$inproc_summary" ||
        die 5 "the in-process analysis failed"
    cat "$process_summary" "$inproc_summary" > "$out/summary.tsv" ||
        die 5 "cannot write summary.tsv"

    # --- candidate record assembly ----------------------------------------
    cand=$out/expected-v2
    mkdir -p "$cand" || die 5 "cannot create $cand"
    cp "$gates" "$cand/gates.txt" || die 5 "cannot copy gates.txt"
    cp "$cases" "$cand/cases.tsv" || die 5 "cannot copy cases.tsv"
    for f in metadata.txt identity.txt pre-run.txt post-run.txt quiescence.txt equality.tsv \
        timings-process.tsv timings-inproc-zig.tsv summary.tsv; do
        cp "$out/$f" "$cand/$f" || die 5 "cannot copy $f"
    done
    ( cd "$repo" && sha256sum \
        Zigolean/ReleaseFast/Benchmark/e2e-gates.txt \
        Zigolean/ReleaseFast/Benchmark/e2e-cases.tsv \
        Zigolean/ReleaseFast/Benchmark/e2e-launch.c \
        Zigolean/ReleaseFast/Benchmark/e2e-analyze.awk \
        Zigolean/ReleaseFast/Benchmark/e2e-run.sh \
        Zigolean/ReleaseFast/Benchmark/checks/verify-e2e.sh ) \
        > "$cand/sources.sha256" || die 5 "cannot write sources.sha256"

    # Close the log before hashing the bundle.
    exec 1>&3 2>&4
    e2e_fd2_saved=
    trap - EXIT

    ( cd "$out" && find . -type f ! -path './expected-v2/*' \
        ! -path './raw-bundle.sha256' -print0 | LC_ALL=C sort -z |
        xargs -0 -r sha256sum | sed 's#  \./#  V2_OUT/#') \
        > "$out/raw-bundle.sha256" || die 5 "cannot write raw-bundle.sha256"
    cp "$out/raw-bundle.sha256" "$cand/raw-bundle.sha256" ||
        die 5 "cannot copy raw-bundle.sha256"

    printf 'e2e-run: capture ok at %s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
}

# --- go -------------------------------------------------------------------

require_env
check_out

if [ "$mode" = preflight ]; then
    host_identity
    quiet_gate
    tool_identity
    check_v1
    check_driver
    check_declarations
    verify_corpus
    printf 'e2e-run: preflight ok; host %s; worker %s (%s); corpus 10+18\n' \
        "$host_digest" "$V2_WORKER" "$V2_ZONE"
    exit 0
fi

capture_body
rc=$?
[ "$rc" = 0 ] || exit "$rc"
cat "$out/summary.tsv"
printf 'e2e-run: candidate record at %s\n' "$out/expected-v2"
exit 0
