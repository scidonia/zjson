#!/usr/bin/env bash
# Build and run the native-boundary memory-evidence harness.
#
# The harness calls the public whole-document entry `leanllvm_json_tape_flat`
# from a caller-owned tape, over the tracked differential corpus and a
# deterministic mutation stream.  The staging and the walk are built from the
# pinned kernel sources in six variants: C walk and Zig walk controls, the same
# two under AddressSanitizer + UndefinedBehaviorSanitizer, and a pad-cut pair
# that removes the staging pad the walk relies on.  The gates are the corpus
# observation streams (identical, class-conforming, sanitizer-clean), the
# mutation summary (identical across lanes), and the pad-cut pair (the cut is
# reported by ASan and otherwise clean).
#
# Preflight verifies the pinned tree against the tracked source-hash records
# in `Zjson/ReleaseFast/Differential/expected/metadata.txt` and
# `Zjson/ReleaseFast/Differential/expected-public/metadata.txt` (and the
# historical `source-verification/SHA256SUMS` when present).  The union of
# those records must cover every source this script compiles, and the corpus
# table's own sha256 must match its recorded row.
#
# In the `zjson` checkout the historical `source-verification/pin.env`,
# `source-verification/SHA256SUMS` and the harness source
# `native-memory-harness.c` were not carried over, and the pinned 89250da
# kernel tree is not present.  The script reports those exact missing
# historical prerequisites and exits 2 instead of fabricating them; see
# `docs/RELEASE-VERIFICATION.md`.
#
#   bash Zjson/ReleaseFast/Release/checks/native-memory-evidence.sh
#
# Options:
#   --preflight-only   run only the identity and toolchain checks, then exit 0
#   --strict-ub        also build a UBSan-halt variant and require the recorded
#                      ctz red
#
# The run is runtime evidence for the C/Zig boundary, not a proof.  Outputs go
# outside the repository; the pinned tree is never written.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)

die() { printf 'native-memory-evidence: %s\n' "$*" >&2; exit 2; }
fail() { printf 'native-memory-evidence: FAIL gate=%s: %s\n' "$gate" "$*" >&2; exit 1; }
sha_of() { sha256sum "$1" | cut -d' ' -f1; }

pin_env=$root/source-verification/pin.env
manifest=$root/source-verification/SHA256SUMS
table=$root/Zjson/ReleaseFast/Differential/cases.tsv
tracked_expected=$root/Zjson/ReleaseFast/Differential/expected/metadata.txt
tracked_expected_public=$root/Zjson/ReleaseFast/Differential/expected-public/metadata.txt
harness=$here/native-memory-harness.c

preflight_only=0
strict_ub=0
for arg in "$@"; do
  case $arg in
    --preflight-only) preflight_only=1 ;;
    --strict-ub) strict_ub=1 ;;
    -h|--help)
      printf 'usage: %s [--preflight-only] [--strict-ub]\n' "${0##*/}"
      exit 0
      ;;
    *) die "unknown argument: $arg" ;;
  esac
done

if [ -f "$pin_env" ]; then
  # shellcheck source=../../../../source-verification/pin.env
  . "$pin_env"
fi

src=${LEAN_LLVM_SRC:-${LEAN_LLVM_SRC_DEFAULT:-/tmp/llvm-json}}
zig=${ZIG:-${ZIG_DEFAULT:-/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig}}
cc=${CC:-leanc}
mutants=${MUTANTS:-4096}
seed=${SEED:-1315423911}

blocked=()
[ -f "$pin_env" ] || blocked+=("source-verification/pin.env (89250da pin environment)")
[ -f "$manifest" ] || blocked+=("source-verification/SHA256SUMS (kernel source manifest)")
[ -f "$harness" ] || blocked+=("Zjson/ReleaseFast/Release/checks/native-memory-harness.c (harness source)")
if [ ! -d "$src/kernel/json" ] || [ ! -f "$src/kernel/json/zig/walk_matched.zig" ]; then
  blocked+=("pinned 89250da kernel/json tree at $src (set LEAN_LLVM_SRC to supply it)")
fi
if [ -f "$table" ] && [ ! -d "$root/Zigolean/ReleaseFast/Differential/corpus" ] &&
   grep -q '^[^#].*Zigolean/ReleaseFast/Differential/corpus/' "$table"; then
  blocked+=("corpus paths in Zjson/ReleaseFast/Differential/cases.tsv (recorded under the removed Zigolean/ReleaseFast/Differential/corpus/ tree; its bytes are pinned by expected/metadata.txt)")
fi
if [ "${#blocked[@]}" -gt 0 ]; then
  printf 'native-memory-evidence: blocked: historical prerequisite(s) absent from this zjson checkout:\n' >&2
  printf '  - %s\n' "${blocked[@]}" >&2
  printf 'native-memory-evidence: the harness is not runnable without them; no artifact was fabricated\n' >&2
  exit 2
fi

out=${OUT:-$(mktemp -d /tmp/m4-native-evidence.XXXXXX)}

# The working directory must be outside the repository: only the pinned tree is
# read, and every artifact is written below $OUT.
out=$(realpath -m -- "$out")
case "$out" in
  "$root"|"$root"/*) die "OUT is inside the repository: $out" ;;
esac
mkdir -p "$out" || die "cannot create OUT: $out"
work=$(mktemp -d "$out/work.XXXXXX") || die "cannot create work directory under $out"
mkdir -p "$work/log" "$work/build" "$work/src"

# --- identity and toolchain checks -------------------------------------------
gate=preflight

[ -f "$harness" ] || die "missing harness source: $here/native-memory-harness.c"
[ -d "$src/kernel/json" ] || die "pinned tree has no kernel/json: $src"
[ -d "$src/kernel/json/zig" ] || die "pinned tree has no kernel/json/zig: $src"
[ -f "$src/kernel/json/zig/walk_matched.zig" ] ||
  die "pinned tree has no kernel/json/zig/walk_matched.zig: $src"
[ -f "$manifest" ] || die "missing manifest: $manifest"
[ -f "$table" ] || die "missing corpus table: $table"
command -v "$cc" >/dev/null 2>&1 || die "C compiler not found: $cc"
[ -x "$zig" ] || die "Zig not found or not executable: $zig"

pin_rows=$(awk '$2 ~ /^kernel\/json\//' "$manifest" | wc -l)
[ "$pin_rows" -gt 0 ] || die "no kernel/json rows in $manifest"
if ! ( cd "$src" && awk '$2 ~ /^kernel\/json\//' "$manifest" | sha256sum -c --strict - ) \
    >"$work/pin-manifest.txt" 2>&1; then
  failed=$(sed -n 's/: FAILED.*//p' "$work/pin-manifest.txt" | paste -sd, -)
  [ -n "$failed" ] || failed=$(head -n1 "$work/pin-manifest.txt")
  die "pinned kernel source hash mismatch: $failed"
fi

# The repository manifest pins a subset of the kernel tree.  The union of the
# tracked differential metadata records covers the rest of what the build
# compiles, and every compiled source must have a row there.
[ -f "$tracked_expected" ] || die "missing tracked metadata: $tracked_expected"
[ -f "$tracked_expected_public" ] ||
  die "missing tracked metadata: $tracked_expected_public"
pinned_sources=$work/pinned-sources.txt
awk '$1 == "source.sha256" && $2 ~ /^kernel\/json\// { print $3 "  " $2 }' \
  "$tracked_expected" "$tracked_expected_public" | sort -u > "$pinned_sources"
[ -s "$pinned_sources" ] ||
  die "tracked metadata records no kernel/json source hashes"
tracked_rows=$(wc -l < "$pinned_sources")

compiled_paths=(
  s1_block.c
  entry.c
  escape.c
  utf8.c
  tape_native.c
  tape_flat.c
  tape_flat.h
  tape_native.h
  tape_flat_walk.c
  tape_flat_walk_empty.c
  stage2.c
  zig/walk_matched.zig
  zig/walk.zig
  zig/c_helpers.c
)
compiled_total=${#compiled_paths[@]}
compiled_covered=0
for rel in "${compiled_paths[@]}"; do
  if awk -v p="kernel/json/$rel" '$2 == p { found = 1 } END { exit(found ? 0 : 1) }' \
      "$pinned_sources"; then
    compiled_covered=$((compiled_covered + 1))
  else
    die "compiled source kernel/json/$rel is not recorded in the tracked metadata"
  fi
done

if ! ( cd "$src" && sha256sum -c --strict "$pinned_sources" ) \
    >"$work/pin-check.txt" 2>&1; then
  failed=$(sed -n 's/: FAILED.*//p' "$work/pin-check.txt" | paste -sd, -)
  if [ -z "$failed" ]; then
    failed=$(sed -n 's/^sha256sum: //p' "$work/pin-check.txt" | paste -sd, -)
  fi
  [ -n "$failed" ] || failed=$(head -n1 "$work/pin-check.txt")
  die "pinned kernel source hash mismatch: $failed"
fi

table_want=$(awk '$1 == "source.sha256" && ($2 == "Zjson/ReleaseFast/Differential/cases.tsv" || $2 == "Zigolean/ReleaseFast/Differential/cases.tsv") { print $3 }' \
  "$tracked_expected" | sort -u)
[ -n "$table_want" ] ||
  die "tracked metadata does not record the corpus table sha256"
[ "$(printf '%s\n' "$table_want" | wc -l)" -eq 1 ] ||
  die "tracked metadata records conflicting corpus table sha256 values"
table_sha=$(sha_of "$table")
[ "$table_sha" = "$table_want" ] ||
  die "corpus table sha256 mismatch: got $table_sha want $table_want"

corpus_rows=0
while IFS=$'\t' read -r name rel cls depth bytes sha; do
  case $name in \#*|name|'') continue ;; esac
  [ -n "${sha:-}" ] || die "malformed corpus row: $name"
  [ -f "$root/$rel" ] || die "missing corpus document: $rel"
  got_bytes=$(wc -c < "$root/$rel")
  [ "$got_bytes" = "$bytes" ] ||
    die "corpus length mismatch case=$name bytes=$got_bytes want=$bytes"
  got_sha=$(sha256sum "$root/$rel" | cut -d' ' -f1)
  [ "$got_sha" = "$sha" ] || die "corpus sha256 mismatch case=$name"
  corpus_rows=$((corpus_rows + 1))
done < "$table"
[ "$corpus_rows" -eq 42 ] ||
  die "corpus table has $corpus_rows data rows, want 42"

zig_version=$("$zig" version 2>/dev/null || true)
[ "$zig_version" = "0.17.1" ] ||
  die "Zig version is '${zig_version:-unreadable}', want 0.17.1"

cat > "$work/tiny.c" <<'TINY'
#include <stdlib.h>

int main(void) {
    int *p = (int *)malloc(sizeof *p);
    int v;
    if (!p) return 2;
    *p = 7;
    v = *p;
    free(p);
    return v == 7 ? 0 : 3;
}
TINY
"$cc" -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
  "$work/tiny.c" -o "$work/tiny" ||
  die "tiny ASan+UBSan compile/link failed"
if ! ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=0 \
    "$work/tiny" >/dev/null 2>"$work/tiny.err"; then
  die "tiny ASan+UBSan run failed: $(head -n1 "$work/tiny.err" 2>/dev/null || true)"
fi

printf 'preflight: pin=%s manifest_rows=%s tracked_rows=%s compiled_sources=%s/%s tracked=verified corpus_rows=%s table=sha256-ok zig=%s sanitizer_runtime=ok\n' \
  "${LEAN_LLVM_COMMIT:-unreported}" "$pin_rows" "$tracked_rows" \
  "$compiled_covered" "$compiled_total" "$corpus_rows" "$zig_version"
if [ "$preflight_only" -eq 1 ]; then
  exit 0
fi

# --- build flags -------------------------------------------------------------
kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$src/kernel/json")
san=(-fsanitize=address,undefined -fno-omit-frame-pointer -g)
ubsan_halt=(-fsanitize=undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -g)
walkflags=(-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=1
           -DFLAT_BODYVAL_TABLE=1 -DFLAT_PADDED_BASE=1 -DFLAT_FAST_NUM=1
           -DFLAT_RUNTIME_NOESC=0)
cflat=(-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1
       -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1 -DFLAT_EMIT_POS8=0)
zigflat=(-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1
         -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1
         -DFLAT_WALK_NOPOL=leanllvm_json_zig_walk_val_nopol
         -DFLAT_WALK_POL=leanllvm_json_zig_walk_val_pol
         -DFLAT_WALK_EMPTY=leanllvm_json_zig_walk_empty)
zig_target=${ZIG_TARGET:-x86_64-linux-gnu}
zig_mcpu=${ZIG_MCPU:-x86_64_v3+pclmul}

build_common() { # dir extra...
  local d=$1
  local f
  shift
  mkdir -p "$d/obj" || return 1
  for f in s1_block entry escape utf8 tape_native; do
    "$cc" "${kflags[@]}" "$@" -c "$src/kernel/json/$f.c" -o "$d/obj/$f.o" || return 1
  done
  "$cc" "${kflags[@]}" "$@" -c "$harness" -o "$d/obj/harness.o" || return 1
}

build_cwalk() { # dir tape_flat_source extra...
  local d=$1
  local tf=$2
  local arm name pol
  shift 2
  build_common "$d" "$@" || return 1
  "$cc" "${kflags[@]}" "$@" "${cflat[@]}" -c "$tf" -o "$d/obj/tape_flat.o" || return 1
  for arm in nopol:0 pol:1; do
    name=${arm%%:*}
    pol=${arm##*:}
    "$cc" "${kflags[@]}" "$@" "${walkflags[@]}" \
      -DFLAT_WALK_NAME=leanllvm_json_walk_flat_$name \
      -DFLAT_STAGE2_NAME=stage2_flat_$name -DFLAT_POLICY=$pol \
      -c "$src/kernel/json/tape_flat_walk.c" -o "$d/obj/walk_$name.o" || return 1
  done
  "$cc" "${kflags[@]}" "$@" "${walkflags[@]}" -DFLAT_POLICY=0 \
    -DFLAT_WALK_SECTION=1 -DFLAT_WALK_ALIGN=4096 \
    -c "$src/kernel/json/tape_flat_walk_empty.c" -o "$d/obj/walk_empty.o" || return 1
  "$cc" "${kflags[@]}" "$@" -o "$d/harness" "$d"/obj/*.o || return 1
}

build_zigwalk() { # dir zig_opt extra...
  local d=$1 zopt=$2
  shift 2
  build_common "$d" "$@" || return 1
  "$zig" build-obj "$src/kernel/json/zig/walk_matched.zig" \
    -target "$zig_target" -mcpu "$zig_mcpu" -O "$zopt" \
    -fPIC -fcompiler-rt -I "$src/kernel/json" \
    -femit-bin="$d/obj/walk.o" || return 1
  "$cc" "${kflags[@]}" "$@" -c "$src/kernel/json/zig/c_helpers.c" \
    -o "$d/obj/c_helpers.o" || return 1
  "$cc" "${kflags[@]}" "$@" "${zigflat[@]}" \
    -c "$src/kernel/json/tape_flat.c" -o "$d/obj/tape_flat.o" || return 1
  "$cc" "${kflags[@]}" "$@" -o "$d/harness" "$d"/obj/*.o || return 1
}

# A copy of the pinned staging with the pad the walk reads removed.  The pinned
# tree is only read; the edit lands in the work directory.
padcut_src=$work/src/tape_flat_padcut.c
if [ "$(grep -cE '^#define TAPE_PAD_AFTER[[:space:]]+128[[:space:]]*$' \
      "$src/kernel/json/tape_flat.c" || true)" -ne 1 ]; then
  die "pinned tape_flat.c has no single 'TAPE_PAD_AFTER 128' line"
fi
sed -E 's/^#define TAPE_PAD_AFTER[[:space:]]+128[[:space:]]*$/#define TAPE_PAD_AFTER 0/' \
  "$src/kernel/json/tape_flat.c" > "$padcut_src"
if [ "$(grep -cE '^#define TAPE_PAD_AFTER[[:space:]]+0[[:space:]]*$' \
      "$padcut_src" || true)" -ne 1 ]; then
  die "pad-cut copy did not take the TAPE_PAD_AFTER 0 edit"
fi

gate=build
build_cwalk "$work/build/control-c" "$src/kernel/json/tape_flat.c" ||
  die "build failed: control-c"
build_zigwalk "$work/build/control-zig" ReleaseFast ||
  die "build failed: control-zig"
build_cwalk "$work/build/asan-c" "$src/kernel/json/tape_flat.c" "${san[@]}" ||
  die "build failed: asan-c"
build_zigwalk "$work/build/asan-zig" ReleaseSafe "${san[@]}" ||
  die "build failed: asan-zig"
build_cwalk "$work/build/padcut-asan" "$padcut_src" "${san[@]}" ||
  die "build failed: padcut-asan"
build_cwalk "$work/build/padcut-control" "$padcut_src" ||
  die "build failed: padcut-control"
printf 'build: six variants built under %s\n' "$work/build"

# --- sanitizer stderr policy -------------------------------------------------
# The one recorded UBSan finding is the ctz(0) diagnostic at the recorded
# stage-1 sites.  GCC spells the callee `ctz` in some releases and
# `__builtin_ctz` in others; both are the same diagnostic.  Any other site, or
# any other UBSan diagnostic, is a gate failure.
known_ub_re='(entry\.c:(117|118|121|122|123)|escape\.c:(76|77|78|79|80|81|82))(:[0-9]+)?: runtime error: passing zero to (__builtin_)?ctz\(\), which is not a valid argument'

ub_sites() { # errfile
  grep -cE "$known_ub_re" "$1" 2>/dev/null || true
}

check_sanitizer_stderr() { # gate name errfile
  local g=$1 name=$2 err=$3 bad
  if grep -q 'ERROR: AddressSanitizer' "$err" 2>/dev/null; then
    gate=$g
    fail "AddressSanitizer report in $name stderr ($err)"
  fi
  bad=$(grep -E 'runtime error:' "$err" 2>/dev/null | grep -vE "$known_ub_re" || true)
  if [ -n "$bad" ]; then
    gate=$g
    fail "unexpected UBSan report in $name: ${bad%%$'\n'*}"
  fi
}

LAST_RC=0
run_cases_into() { # exe out err
  LAST_RC=0
  ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 \
  UBSAN_OPTIONS=print_stacktrace=0 \
    "$1" --cases "$table" "$root" > "$2" 2> "$3" || LAST_RC=$?
}

run_mutate_into() { # exe out err
  LAST_RC=0
  ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 \
  UBSAN_OPTIONS=print_stacktrace=0 \
    "$1" --mutate "$table" "$root" "$mutants" "$seed" > "$2" 2> "$3" || LAST_RC=$?
}

# --- gate 1: corpus observation ---------------------------------------------
gate=corpus
variants=(control-c control-zig asan-c asan-zig)
for v in "${variants[@]}"; do
  run_cases_into "$work/build/$v/harness" \
    "$work/log/$v.cases.out" "$work/log/$v.cases.err"
  [ "$LAST_RC" -eq 0 ] || fail "$v corpus harness exited $LAST_RC"
  check_sanitizer_stderr corpus "$v corpus" "$work/log/$v.cases.err"
done

for v in control-zig asan-c asan-zig; do
  cmp -s "$work/log/control-c.cases.out" "$work/log/$v.cases.out" ||
    fail "observation stream of $v differs from control-c"
done

rows=$(wc -l < "$work/log/control-c.cases.out")
[ "$rows" -eq "$corpus_rows" ] ||
  fail "observation stream has $rows rows, want $corpus_rows"

awk -F'\t' '
  BEGIN { ok = 1 }
  {
    cls = ""; st = "";
    for (i = 1; i <= NF; i++) {
      if ($i ~ /^class=/) cls = substr($i, 7);
      else if ($i ~ /^status=/) st = substr($i, 8);
    }
    if (cls == "accept" && st != "ok") {
      printf "accept row %s status=%s\n", $2, st > "/dev/stderr"; ok = 0;
    } else if (cls == "reject" && st != "invalid") {
      printf "reject row %s status=%s\n", $2, st > "/dev/stderr"; ok = 0;
    } else if (cls == "stage" && st != "invalid") {
      printf "stage row %s status=%s\n", $2, st > "/dev/stderr"; ok = 0;
    } else if (cls == "limit" && st != "depthExceeded") {
      printf "limit row %s status=%s\n", $2, st > "/dev/stderr"; ok = 0;
    } else if (cls != "accept" && cls != "reject" && cls != "stage" &&
               cls != "limit") {
      printf "unknown class %s row %s\n", cls, $2 > "/dev/stderr"; ok = 0;
    }
  }
  END { exit ok ? 0 : 1 }
' "$work/log/control-c.cases.out" || fail "corpus class conformance"

printf 'corpus: rows=%s streams=identical classes=conform\n' "$rows"

# --- gate 2: mutation differential ------------------------------------------
gate=mutation
for v in asan-c asan-zig; do
  run_mutate_into "$work/build/$v/harness" \
    "$work/log/$v.mutate.out" "$work/log/$v.mutate.err"
  [ "$LAST_RC" -eq 0 ] || fail "$v mutation harness exited $LAST_RC"
  check_sanitizer_stderr mutation "$v mutation" "$work/log/$v.mutate.err"
  [ "$(wc -l < "$work/log/$v.mutate.out")" -eq 1 ] ||
    fail "$v mutation summary is not one line"
done
cmp -s "$work/log/asan-c.mutate.out" "$work/log/asan-zig.mutate.out" ||
  fail "mutation summaries differ between asan-c and asan-zig"

mline=$(cat "$work/log/asan-c.mutate.out")
[[ $mline =~ ^mutations=([0-9]+)\ accepted=([0-9]+)\ refused=([0-9]+)\ canary=ok\ spans=ok$ ]] ||
  fail "malformed mutation summary: $mline"
[ "$((10#${BASH_REMATCH[1]}))" -eq "$mutants" ] ||
  fail "mutation summary reports ${BASH_REMATCH[1]} mutants, want $mutants"
[ "$((10#${BASH_REMATCH[2]} + 10#${BASH_REMATCH[3]}))" -eq "$mutants" ] ||
  fail "mutation summary accepted+refused does not equal $mutants"
printf 'mutation: %s lanes=identical\n' "$mline"

# --- gate 3: pad-cut pair ----------------------------------------------------
gate=padcut
run_cases_into "$work/build/padcut-asan/harness" \
  "$work/log/padcut-asan.cases.out" "$work/log/padcut-asan.cases.err"
padcut_asan_rc=$LAST_RC
[ "$padcut_asan_rc" -ne 0 ] ||
  fail "padcut-asan exited 0; the removed pad was not detected"
grep -q 'ERROR: AddressSanitizer' "$work/log/padcut-asan.cases.err" ||
  fail "padcut-asan produced no AddressSanitizer report"
grep -qF 'READ of size 32' "$work/log/padcut-asan.cases.err" ||
  fail "padcut-asan report does not name the 32-byte read"
grep -qF 'tape_flat_padcut.c:420' "$work/log/padcut-asan.cases.err" ||
  fail "padcut-asan report does not name the cut staging line"

run_cases_into "$work/build/padcut-control/harness" \
  "$work/log/padcut-control.cases.out" "$work/log/padcut-control.cases.err"
padcut_control_rc=$LAST_RC
[ "$padcut_control_rc" -eq 0 ] ||
  fail "padcut-control exited $padcut_control_rc without sanitizers"
if [ -s "$work/log/padcut-control.cases.err" ]; then
  fail "padcut-control stderr is not empty"
fi
padcut_control_rows=$(wc -l < "$work/log/padcut-control.cases.out")
[ "$padcut_control_rows" -eq "$corpus_rows" ] ||
  fail "padcut-control printed $padcut_control_rows rows, want $corpus_rows"
printf 'padcut: asan=report control=clean\n'

# --- optional: the recorded UB red, made reproducible ------------------------
strict_ub_rc=
strict_ub_sites=
if [ "$strict_ub" -eq 1 ]; then
  gate=strict-ub
  build_cwalk "$work/build/ub-halt" "$src/kernel/json/tape_flat.c" "${ubsan_halt[@]}" ||
    die "build failed: ub-halt"
  run_cases_into "$work/build/ub-halt/harness" \
    "$work/log/ub-halt.cases.out" "$work/log/ub-halt.cases.err"
  strict_ub_rc=$LAST_RC
  [ "$strict_ub_rc" -ne 0 ] ||
    fail "UBSan-halt corpus run exited 0; the recorded ctz red was not observed"
  strict_ub_sites=$(ub_sites "$work/log/ub-halt.cases.err")
  [ "$strict_ub_sites" -ge 1 ] ||
    fail "UBSan-halt run aborted without a known ctz site"
  bad=$(grep -E 'runtime error:' "$work/log/ub-halt.cases.err" 2>/dev/null |
        grep -vE "$known_ub_re" || true)
  if [ -n "$bad" ]; then
    fail "UBSan-halt run reached an unexpected site: ${bad%%$'\n'*}"
  fi
  printf 'strict-ub: exit=%s known_ctz_sites=%s (expected red)\n' \
    "$strict_ub_rc" "$strict_ub_sites"
fi

# --- metadata and summary ----------------------------------------------------
rel_of() { printf '%s' "${1#"$root"/}"; }

source_files=(
  kernel/json/s1_block.c
  kernel/json/entry.c
  kernel/json/escape.c
  kernel/json/utf8.c
  kernel/json/tape_native.c
  kernel/json/tape_flat.c
  kernel/json/tape_flat.h
  kernel/json/tape_native.h
  kernel/json/tape_flat_walk.c
  kernel/json/tape_flat_walk_empty.c
  kernel/json/zig/walk_matched.zig
  kernel/json/zig/c_helpers.c
)

{
  printf 'metadata.version 1\n'
  printf 'source.root %s\n' "$src"
  printf 'source.commit %s\n' "${LEAN_LLVM_COMMIT:-unreported}"
  printf 'source.manifest %s\n' "$(rel_of "$manifest")"
  printf 'source.manifest.sha256 %s\n' "$(sha_of "$manifest")"
  printf 'pin.manifest.sha256 %s\n' "$(sha_of "$manifest")"
  printf 'pin.tracked_metadata.expected %s\n' "$(sha_of "$tracked_expected")"
  printf 'pin.tracked_metadata.expected_public %s\n' "$(sha_of "$tracked_expected_public")"
  printf 'pin.tracked_rows %s\n' "$tracked_rows"
  printf 'pin.table.sha256 %s\n' "$table_sha"
  printf 'pin.compiled_covered %s/%s\n' "$compiled_covered" "$compiled_total"
  printf 'source.harness %s\n' "$(rel_of "$harness")"
  printf 'source.harness.sha256 %s\n' "$(sha_of "$harness")"
  printf 'source.table %s\n' "$(rel_of "$table")"
  printf 'source.table.sha256 %s\n' "$(sha_of "$table")"
  printf 'source.table.rows %s\n' "$corpus_rows"
  for f in "${source_files[@]}"; do
    printf 'source.sha256 %s %s\n' "$f" "$(sha_of "$src/$f")"
  done
  printf 'tool.cc.path %s\n' "$(command -v "$cc" || printf '%s' "$cc")"
  printf 'tool.cc.version %s\n' "$("$cc" --version 2>/dev/null | head -n1)"
  printf 'tool.zig.path %s\n' "$zig"
  printf 'tool.zig.version %s\n' "$("$zig" version)"
  printf 'build.cflags %s\n' "${kflags[*]}"
  printf 'build.sanitizer %s\n' "${san[*]}"
  printf 'build.ubsan_halt %s\n' "${ubsan_halt[*]}"
  printf 'build.walk_flags %s\n' "${walkflags[*]}"
  printf 'build.c_walk_flat %s\n' "${cflat[*]}"
  printf 'build.zig_walk_flat %s\n' "${zigflat[*]}"
  printf 'build.zig_command %s build-obj %s -target %s -mcpu %s -fPIC -fcompiler-rt -I %s -femit-bin=<dir>/obj/walk.o\n' \
    "$zig" "$src/kernel/json/zig/walk_matched.zig" "$zig_target" "$zig_mcpu" \
    "$src/kernel/json"
  printf 'work.dir %s\n' "$work"
  for v in "${variants[@]}"; do
    printf 'stream.sha256 %s %s\n' "$v" "$(sha_of "$work/log/$v.cases.out")"
  done
  for v in "${variants[@]}"; do
    printf 'ub.count %s %s\n' "$v" "$(ub_sites "$work/log/$v.cases.err")"
  done
  printf 'mutation.count %s\n' "$mutants"
  printf 'mutation.seed %s\n' "$seed"
  printf 'mutation.summary asan-c %s\n' "$(cat "$work/log/asan-c.mutate.out")"
  printf 'mutation.summary asan-zig %s\n' "$(cat "$work/log/asan-zig.mutate.out")"
  printf 'mutation.ub.count asan-c %s\n' "$(ub_sites "$work/log/asan-c.mutate.err")"
  printf 'mutation.ub.count asan-zig %s\n' "$(ub_sites "$work/log/asan-zig.mutate.err")"
  printf 'padcut.asan.exit %s\n' "$padcut_asan_rc"
  printf 'padcut.asan.report AddressSanitizer\n'
  printf 'padcut.control.exit %s\n' "$padcut_control_rc"
  printf 'padcut.control.stderr_bytes %s\n' \
    "$(wc -c < "$work/log/padcut-control.cases.err")"
  if [ "$strict_ub" -eq 1 ]; then
    printf 'strict_ub.exit %s\n' "$strict_ub_rc"
    printf 'strict_ub.known_ctz_sites %s\n' "$strict_ub_sites"
  else
    printf 'strict_ub.enabled 0\n'
  fi
} > "$out/metadata.txt"

{
  printf 'source=%s\n' "$src"
  printf 'artifacts=%s\n' "$out"
  printf 'cc=%s zig=%s\n' "$("$cc" --version 2>/dev/null | head -n1)" "$zig_version"
  printf 'corpus: rows=%s streams=identical classes=conform\n' "$rows"
  printf 'mutation.count %s\n' "$mutants"
  printf 'mutation.seed %s\n' "$seed"
  printf 'mutation: %s lanes=identical\n' "$mline"
  printf 'padcut: asan=report control=clean\n'
  if [ "$strict_ub" -eq 1 ]; then
    printf 'strict-ub: expected red observed (exit=%s, known_ctz_sites=%s)\n' \
      "$strict_ub_rc" "$strict_ub_sites"
  fi
  printf 'claim: runtime evidence for the unverified C/Zig boundary; not a proof\n'
} > "$out/summary.txt"

cat "$out/summary.txt"
