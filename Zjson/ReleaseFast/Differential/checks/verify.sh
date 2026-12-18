#!/usr/bin/env bash
# Reproduce and gate the ReleaseFast semantic-fidelity differential.
#
#   bash Zjson/ReleaseFast/Differential/checks/verify.sh
#
# Re-runs the differential, checks the pinned source and tool versions, gates
# the native link's undefined symbols, requires the recorded observations and
# metadata bytes, requires the corpus and comparison coverage, and requires
# every mutating control (including the canary, stage and exposed-public
# controls) to fail for its named field while the no-op control passes.
#
# Historical prerequisites are absent in the zjson checkout:
# `source-verification/pin.env`, `source-verification/SHA256SUMS`, the recorded
# driver `Zjson/ReleaseFast/Differential/Driver.c`, and the pinned 89250da
# kernel tree.  `cases.tsv` also records corpus paths under the removed
# `Zigolean/ReleaseFast/Differential/corpus/` tree, and its bytes are pinned by
# `expected/metadata.txt`, so rewriting them would fabricate the recorded
# differential identity.  The check reports these exact blockers and exits 2
# instead of running or inventing them; see `docs/RELEASE-VERIFICATION.md`.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
root=$(pwd)

d=Zjson/ReleaseFast/Differential
exp=$d/expected
out=${R6_OUT:-/tmp/r6-differential-out}
table=$d/cases.tsv

pin_env=$root/source-verification/pin.env
manifest=$root/source-verification/SHA256SUMS
die() { printf 'verify: %s\n' "$*" >&2; exit 1; }

blocked=()
[ -f "$pin_env" ] || blocked+=("source-verification/pin.env")
if [ -f "$pin_env" ]; then
  # shellcheck source=../../../../source-verification/pin.env
  . "$pin_env"
fi
[ -f "$manifest" ] || blocked+=("source-verification/SHA256SUMS")
[ -f "$d/Driver.c" ] || blocked+=("Zjson/ReleaseFast/Differential/Driver.c")
src_default=${LEAN_LLVM_SRC:-${LEAN_LLVM_SRC_DEFAULT:-/tmp/llvm-json}}
if [ ! -d "$src_default/kernel/json" ] || [ ! -f "$src_default/kernel/json/zig/walk_matched.zig" ]; then
  blocked+=("pinned 89250da kernel tree at $src_default (set LEAN_LLVM_SRC to supply it)")
fi
if [ -f "$table" ] && [ ! -d "$root/Zigolean/ReleaseFast/Differential/corpus" ] &&
   grep -q '^[^#].*Zigolean/ReleaseFast/Differential/corpus/' "$table"; then
  blocked+=("corpus paths in $table (recorded under the removed Zigolean/ReleaseFast/Differential/corpus/ tree; its bytes are pinned by expected/metadata.txt)")
fi
if [ "${#blocked[@]}" -gt 0 ]; then
  printf 'verify: blocked: historical differential prerequisites absent from the zjson checkout:\n' >&2
  printf '  - %s\n' "${blocked[@]}" >&2
  printf 'verify: recorded expected/ metadata is retained; no historical artifact was fabricated\n' >&2
  exit 2
fi

src=${LEAN_LLVM_SRC:-${LEAN_LLVM_SRC_DEFAULT:-/tmp/llvm-json}}
zig=${ZIG:-${ZIG_DEFAULT:-/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig}}

[ -f "$exp/metadata.txt" ] || die "missing $exp/metadata.txt"
[ -f "$exp/observations.sha256" ] || die "missing $exp/observations.sha256"
[ -f "$exp/comparisons.tsv" ] || die "missing $exp/comparisons.tsv"
command -v lean >/dev/null 2>&1 || die "lean not found on PATH"
command -v lake >/dev/null 2>&1 || die "lake not found on PATH"
[ -x "$zig" ] || die "pinned Zig not found at $zig"

# --- reproduce ---------------------------------------------------------------
bash "$d/run.sh"

# --- tools -------------------------------------------------------------------
lean_version=$(lean --version | head -n1)
case $lean_version in *4.35.0*) ;; *) die "lean version is $lean_version, want 4.35.0" ;; esac
zig_version=$("$zig" version)
[ "$zig_version" = "$ZIG_VERSION" ] || die "zig version is $zig_version, want $ZIG_VERSION"
if command -v clang >/dev/null 2>&1; then cc_name=clang
elif command -v leanc >/dev/null 2>&1; then cc_name=leanc
else cc_name="$zig cc"; fi
cc_version=$($cc_name --version | head -n1)
printf 'lean: path=%s version=%s\n' "$(command -v lean)" "$lean_version"
printf 'cc: path=%s version=%s\n' "$(command -v "${cc_name%% *}")" "$cc_version"
printf 'zig: path=%s version=%s\n' "$zig" "$zig_version"

# --- recorded build identity -------------------------------------------------
obj_sha=$(grep '^build.walk.object_sha256 ' "$out/metadata.txt" | cut -d' ' -f2)
[ -n "$obj_sha" ] || die "metadata records no walk object hash"
got_obj=$(sha256sum "$out/walk_matched.o" | cut -d' ' -f1)
[ "$got_obj" = "$obj_sha" ] || die "walk object hash differs from the recorded one"
walk_cmd=$(grep '^build.command.walk ' "$out/metadata.txt" | cut -d' ' -f2-)
[ -n "$walk_cmd" ] || die "metadata records no walk build command"
printf 'build.walk.object_sha256 %s\n' "$obj_sha"
printf 'build.command.walk %s\n' "$walk_cmd"
grep '^source.pin.' "$out/metadata.txt" | sed 's/^/pin.record /'
grep '^source.sha256 ' "$out/metadata.txt" | sed 's/^/compiled /'

# The archive is checked when it is present; the record keeps the R1 value.
if [ -n "${LEANLLVM_ARCHIVE:-}" ] && [ -f "${LEANLLVM_ARCHIVE:-}" ]; then
  arch_sha=$(sha256sum "$LEANLLVM_ARCHIVE" | cut -d' ' -f1)
  [ "$arch_sha" = "64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc" ] ||
    die "R1 archive hash mismatch: $arch_sha"
  printf 'archive: sha256=%s verified\n' "$arch_sha"
else
  printf 'archive: not present; R1 recorded sha256=64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc (not checked)\n'
fi

# --- native symbol gate ------------------------------------------------------
nm_bin=$(command -v nm || true)
if [ -z "$nm_bin" ]; then
  nm_bin=$(ls /nix/store/*-binutils-wrapper-*/bin/nm 2>/dev/null | sort | head -n1 || true)
fi
[ -n "$nm_bin" ] || die "nm not found for the undefined-symbol gate"
"$nm_bin" -u "$out/r6-driver" > "$out/nm-undefined.txt"
cat "$out/nm-undefined.txt"
if awk '{print $NF}' "$out/nm-undefined.txt" |
     grep -qE '^(leanllvm_|stage2_|json_walk|llzig_)'; then
  die "native link leaves an unresolved producer symbol"
fi
bad_syms=$(awk '{print $NF}' "$out/nm-undefined.txt" |
  grep -Ev '^(__cxa_finalize|__gmon_start__|_ITM_deregisterTMCloneTable|_ITM_registerTMCloneTable)(@[^ ]*)?$|@GLIBC_[0-9.]+$' || true)
[ -z "$bad_syms" ] || die "unexpected undefined symbol(s): $bad_syms"
printf 'nm: undefined symbols are libc/glibc only\n'

# --- corpus identity ---------------------------------------------------------
corpus_rows=0
while IFS=$'\t' read -r name path cls depth bytes sha; do
  case $name in \#*|name|'') continue ;; esac
  [ -f "$path" ] || die "missing corpus document $path"
  [ "$(wc -c < "$path")" = "$bytes" ] || die "corpus length mismatch case=$name"
  [ "$(sha256sum "$path" | cut -d' ' -f1)" = "$sha" ] || die "corpus sha256 mismatch case=$name"
  corpus_rows=$((corpus_rows + 1))
done < "$table"
printf 'corpus: %s rows verified\n' "$corpus_rows"

for required in raw-noncharacter-multibyte-prefix raw-noncharacter-supplementary \
    raw-noncharacter-escaped utf8-anyhi-clean raw-noncharacter-precedence; do
  awk -F'\t' -v n="$required" '$1==n{found=1} END{exit !found}' "$table" ||
    die "required corpus case $required is missing"
done
printf 'corpus: required raw-noncharacter and prefilter cases present\n'

# --- recorded bytes ----------------------------------------------------------
echo '== recorded observations =='
( cd "$out" && sha256sum -c "$root/$exp/observations.sha256" )
echo '== recorded metadata =='
diff -u "$exp/metadata.txt" "$out/metadata.txt" || die "regenerated metadata differs from expected/metadata.txt"

# --- summary and coverage ----------------------------------------------------
echo '== compare =='
summary=$(grep '^compare:' "$out/compare.txt" | tail -n1)
printf '%s\n' "$summary"
grep '^coverage ' "$out/compare.txt"

agree_rows=$(awk -F'\t' '!/^#/ && NF && $2=="agree"' "$exp/comparisons.tsv" | wc -l)
# The comparison vocabulary is `agree` and `stage-only`; the summary keeps the
# `divergences pinned` counter at zero.
div_rows=0
stage_rows=$(awk -F'\t' '!/^#/ && NF && $2=="stage-only"' "$exp/comparisons.tsv" | wc -l)
total_rows=$(awk -F'\t' '!/^#/ && NF && $1 != "case"' "$exp/comparisons.tsv" | wc -l)
[ "$total_rows" -eq "$corpus_rows" ] || die "comparison table has $total_rows rows, corpus has $corpus_rows"
want_summary="compare: $agree_rows agree, $div_rows divergences pinned, $stage_rows stage-only"
[ "$summary" = "$want_summary" ] || die "summary is '$summary', want '$want_summary'"
printf 'pins: %s agree, %s divergences pinned, %s stage-only\n' "$agree_rows" "$div_rows" "$stage_rows"

arm_line=$(grep '^coverage arms ' "$out/compare.txt")
for arm in empty nopol pol; do
  n=$(printf '%s\n' "$arm_line" | sed -n "s/.* $arm=\([0-9]*\).*/\1/p")
  [ -n "$n" ] && [ "$n" -gt 0 ] || die "arm $arm has no case"
done
printf '%s\n' "$arm_line"
grep '^coverage classes ' "$out/compare.txt"

# --- controls ----------------------------------------------------------------
check_control() {
  local flag=$1 case_name=$2 field=$3 output rc
  set +e
  output=$(bash "$d/compare.sh" "$flag" "$case_name" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || die "control $flag exited $rc, want 1: $output"
  [ "$output" = "mismatch case=$case_name field=$field" ] ||
    die "control $flag printed '$output', want 'mismatch case=$case_name field=$field'"
  printf '%s: exit 1 field=%s\n' "$flag" "$field"
}

set +e
none_out=$(bash "$d/compare.sh" --control-none 2>&1)
none_rc=$?
set -e
[ "$none_rc" -eq 0 ] || die "control-none exited $none_rc: $none_out"
printf '%s\n' "$none_out" | grep -qx "$want_summary" ||
  die "control-none did not report the expected agreement"
printf 'control-none: ok\n'

check_control --control-word empty-object words
check_control --control-count empty-object count
check_control --control-offset refuse-colon offset
check_control --control-reason refuse-colon reason
check_control --control-status empty-object status
check_control --control-arm empty-object arm
check_control --control-refusal empty-object refusal
check_control --control-public empty-object status
check_control --control-stage empty-object stagefirst

# Canary control: the driver must detect a corrupted canary word.
tmp=$(mktemp -d "${TMPDIR:-/tmp}/r6-verify.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
set +e
canary_out=$("$out/r6-driver" --cases "$table" --dump "$tmp/stage.dump" \
  --control-canary empty-object 2>&1)
canary_rc=$?
set -e
[ "$canary_rc" -eq 1 ] || die "canary control exited $canary_rc, want 1: $canary_out"
[ "$canary_out" = "canary violated case=empty-object" ] ||
  die "canary control printed '$canary_out'"
awk -F'\t' '$1=="case" && $2=="empty-object" && $17=="wcanary=ok"{found=1} END{exit !found}' \
  "$out/native.obs" ||
  die "the ordinary run did not report wcanary=ok for empty-object"

# Literal control: the restated fold's badLiteral branch must derive the
# keyword from the shipped public entry, so a whole-keyword comparison fails.
set +e
literal_out=$("$out/r6-driver" --control-literal 2>&1)
literal_rc=$?
set -e
[ "$literal_rc" -eq 0 ] || die "literal control exited $literal_rc, want 0: $literal_out"
printf '%s\n' "$literal_out" |
  grep -q '^literal-control: ok case=tru lit=1 offset=4$' ||
  die "literal control did not report case=tru lit=1 offset=4: $literal_out"
printf '%s\n' "$literal_out" |
  grep -q '^literal-control: ok case=fals lit=2 offset=5$' ||
  die "literal control did not report case=fals lit=2 offset=5: $literal_out"
printf 'literal control: ok\n'

printf 'controls: 9/9 failed as required; control-none: ok; canary control: ok; stage control: ok; literal control: ok\n'
printf 'verify: OK native.obs=%s model.obs=%s metadata=%s\n' \
  "$(sha256sum "$out/native.obs" | cut -d' ' -f1)" \
  "$(sha256sum "$out/model.obs" | cut -d' ' -f1)" \
  "$(sha256sum "$out/metadata.txt" | cut -d' ' -f1)"
