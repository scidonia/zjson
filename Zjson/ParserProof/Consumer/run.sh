#!/usr/bin/env bash
# Build the pinned kernel producer and the model runner, run both over the
# tracked corpus, compare the two observation streams, and write deterministic
# metadata for the observed run.
#
#   bash Zigolean/ParserProof/Consumer/run.sh
#
# Inputs: LEAN_LLVM_SRC (default: source-verification/pin.env's
# LEAN_LLVM_SRC_DEFAULT), CC (default: cc), CONSUMER_OUT (default:
# /tmp/h4-consumer-out). The work directory lives outside the repository, and
# this script never writes expected/.
set -euo pipefail

cd "$(dirname "$0")/../../.."
root=$(pwd)

# shellcheck source=../../../source-verification/pin.env
. source-verification/pin.env

consumer=Zigolean/ParserProof/Consumer
src=${LEAN_LLVM_SRC:-$LEAN_LLVM_SRC_DEFAULT}
cc=${CC:-cc}
out=${CONSUMER_OUT:-/tmp/h4-consumer-out}
table=$consumer/cases.tsv
manifest=source-verification/SHA256SUMS

lean_prefix=${LEAN_PREFIX:-/nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4.35.0/bin}
cc_prefix=${CC_PREFIX:-/nix/store/1pin5ppvqb4k98yms7xw7xpwb88gilwh-gcc-wrapper-15.3.0/bin}
[ -d "$lean_prefix" ] && PATH=$lean_prefix:$PATH
[ -d "$cc_prefix" ] && PATH=$cc_prefix:$PATH
export PATH

die() { printf 'run: %s\n' "$*" >&2; exit 1; }

[ -d "$src/kernel/json" ] || die "pinned kernel source not found at $src (set LEAN_LLVM_SRC)"
[ -f "$manifest" ] || die "missing $manifest"
[ -f "$table" ] || die "missing $table"
command -v "$cc" >/dev/null 2>&1 || die "C compiler $cc not found (set CC)"
command -v lean >/dev/null 2>&1 || die "lean not found on PATH"
command -v lake >/dev/null 2>&1 || die "lake not found on PATH"

mkdir -p "$out/obj"

# --- pinned source check: every kernel/json row of the pin manifest ----------
pin_rows=$(awk '$2 ~ /^kernel\/json\//' "$manifest" | wc -l)
[ "$pin_rows" -gt 0 ] || die "no kernel/json rows in $manifest"
( cd "$src" && awk '$2 ~ /^kernel\/json\//' "$root/$manifest" | sha256sum -c --strict - ) \
  > "$out/pin-check.txt" || { cat "$out/pin-check.txt" >&2; die "pinned source hash mismatch"; }
printf 'pin: %s kernel/json rows verified\n' "$pin_rows"

# --- compile the pinned units ------------------------------------------------
cflags=(-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I "$src/kernel/json")
compile() {
  local obj=$1 srcfile=$2
  shift 2
  "$cc" "${cflags[@]}" "$@" -c "$srcfile" -o "$out/obj/$obj"
}

compile kernel_driver.o "$consumer/KernelDriver.c"
compile tape_flat.o "$src/kernel/json/tape_flat.c"
compile tape_native.o "$src/kernel/json/tape_native.c"
compile s1_block.o "$src/kernel/json/s1_block.c"
compile entry.o "$src/kernel/json/entry.c"
compile escape.o "$src/kernel/json/escape.c"
compile utf8.o "$src/kernel/json/utf8.c"
compile tape_flat_walk_nopol.o "$src/kernel/json/tape_flat_walk.c" \
  -DFLAT_WALK_NAME=leanllvm_json_walk_flat_nopol -DFLAT_POLICY=0 \
  -DFLAT_STAGE2_NAME=stage2_flat_nopol
compile tape_flat_walk_pol.o "$src/kernel/json/tape_flat_walk.c" \
  -DFLAT_WALK_NAME=leanllvm_json_walk_flat_pol -DFLAT_POLICY=1 \
  -DFLAT_STAGE2_NAME=stage2_flat_pol

"$cc" -o "$out/kernel-driver" \
  "$out/obj/kernel_driver.o" "$out/obj/tape_flat.o" \
  "$out/obj/tape_native.o" "$out/obj/s1_block.o" \
  "$out/obj/entry.o" "$out/obj/escape.o" "$out/obj/utf8.o" \
  "$out/obj/tape_flat_walk_nopol.o" "$out/obj/tape_flat_walk_pol.o"

# --- build and run both sides ------------------------------------------------
if ! lake build Zigolean.ParserProof.Consumer.ModelRunner \
      > "$out/lake-build.txt" 2>&1; then
  cat "$out/lake-build.txt" >&2
  die "model module build failed"
fi

"$out/kernel-driver" "$table" > "$out/native.obs"
lake env lean --run "$consumer/ModelRunner.lean" > "$out/model.obs"

bash "$consumer/compare.sh" | tee "$out/compare.txt"

# --- deterministic metadata --------------------------------------------------
sha_of() { sha256sum "$1" | cut -d' ' -f1; }
display_kernel() { printf '%s\n' "${1#"$src"/}"; }
display_repo() { printf '%s\n' "${1#"$root"/}"; }

used=$(
  printf '%s\n' \
    "$consumer/KernelDriver.c" \
    "$src/kernel/json/entry.c" \
    "$src/kernel/json/entry.h" \
    "$src/kernel/json/escape.c" \
    "$src/kernel/json/escape.h" \
    "$src/kernel/json/s1_block.c" \
    "$src/kernel/json/s1_block.h" \
    "$src/kernel/json/s1_block_impl.h" \
    "$src/kernel/json/stage2.c" \
    "$src/kernel/json/stage2.h" \
    "$src/kernel/json/tape_bodyscan.h" \
    "$src/kernel/json/tape_flat.c" \
    "$src/kernel/json/tape_flat.h" \
    "$src/kernel/json/tape_flat_walk.c" \
    "$src/kernel/json/tape_native.c" \
    "$src/kernel/json/tape_native.h" \
    "$src/kernel/json/tape_pos.h" \
    "$src/kernel/json/tape_sink.h" \
    "$src/kernel/json/tape_walk.c" \
    "$src/kernel/json/utf8.c" \
    "$src/kernel/json/utf8.h"
)

total=0; accepts=0; limits=0; rejects=0
{
  printf 'metadata.version 1\n'
  printf 'source.commit %s\n' "$LEAN_LLVM_COMMIT"
  printf 'source.root %s\n' "$src"
  printf 'source.manifest.sha256 %s\n' "$(sha_of "$manifest")"
  printf 'source.manifest.kernel_rows %s\n' "$pin_rows"
  outside=$(awk '$2 !~ /^kernel\/json\// { print $2 }' "$manifest" |
    while IFS= read -r p; do [ -e "$src/$p" ] || printf '%s,' "$p"; done)
  outside=${outside%,}
  printf 'source.manifest.outside_tree %s\n' "${outside:-none}"
  while IFS= read -r path; do
    case $path in
      "$consumer"/*) printf 'source.sha256 %s %s\n' "$(display_repo "$path")" "$(sha_of "$path")" ;;
      *) printf 'source.sha256 %s %s\n' "$(display_kernel "$path")" "$(sha_of "$path")" ;;
    esac
  done <<< "$used"
  printf 'cases.tsv.sha256 %s\n' "$(sha_of "$table")"
  printf 'modelrunner.sha256 %s\n' "$(sha_of "$consumer/ModelRunner.lean")"
  printf 'path.prefix.lean %s\n' "$lean_prefix"
  printf 'path.prefix.cc %s\n' "$cc_prefix"
  printf 'lean.path %s\n' "$(command -v lean)"
  printf 'lean.version %s\n' "$(lean --version | head -n1)"
  printf 'cc.path %s\n' "$(command -v "$cc")"
  printf 'cc.version %s\n' "$("$cc" --version | head -n1)"
  printf 'flags.compile -O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I %s/kernel/json\n' "$src"
  printf 'build.compile.units KernelDriver.c tape_flat.c tape_native.c s1_block.c entry.c escape.c utf8.c tape_flat_walk.c(FLAT_POLICY=0) tape_flat_walk.c(FLAT_POLICY=1)\n'
  printf 'build.walk.defines nopol=FLAT_WALK_NAME=leanllvm_json_walk_flat_nopol,FLAT_POLICY=0,FLAT_STAGE2_NAME=stage2_flat_nopol pol=FLAT_WALK_NAME=leanllvm_json_walk_flat_pol,FLAT_POLICY=1,FLAT_STAGE2_NAME=stage2_flat_pol\n'
  printf 'build.command lake build Zigolean.ParserProof.Consumer.ModelRunner\n'
  printf 'run.command lake env lean --run %s/ModelRunner.lean\n' "$consumer"
  printf 'driver.sha256 %s\n' "$(sha_of "$out/kernel-driver")"
  printf 'native.obs.sha256 %s\n' "$(sha_of "$out/native.obs")"
  printf 'model.obs.sha256 %s\n' "$(sha_of "$out/model.obs")"
  while IFS=$'\t' read -r name path cls; do
    bytes=$(wc -c < "$path")
    printf 'corpus.case %s bytes=%s sha256=%s class=%s\n' \
      "$name" "$bytes" "$(sha_of "$path")" "$cls"
    total=$((total + 1))
    case $cls in
      accept) accepts=$((accepts + 1)) ;;
      limit) limits=$((limits + 1)) ;;
      reject) rejects=$((rejects + 1)) ;;
      *) die "unknown class $cls for $name" ;;
    esac
  done < <(awk -F'\t' '!/^#/ && NF && $1 != "name" { print $1 "\t" $2 "\t" $3 }' "$table")
  printf 'corpus.cases %s\n' "$total"
  printf 'corpus.accept %s\n' "$accepts"
  printf 'corpus.limit %s\n' "$limits"
  printf 'corpus.reject %s\n' "$rejects"
} > "$out/metadata.txt"

printf 'run: wrote %s (native %s, model %s)\n' "$out/metadata.txt" \
  "$(sha_of "$out/native.obs")" "$(sha_of "$out/model.obs")"
