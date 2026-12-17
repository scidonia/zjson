#!/usr/bin/env bash
# Build the pinned staging and the stock Zig walk, run both against the Lean
# model over the tracked corpus, compare the two observation streams, and write
# deterministic metadata for the observed run.
#
#   bash Zigolean/ReleaseFast/Differential/run.sh
#
# Inputs: LEAN_LLVM_SRC (default /tmp/llvm-json, the extracted R1 archive),
# ZIG (default the pinned 0.17.1 store path), R6_OUT (default
# /tmp/r6-differential-out). The work directory lives outside the repository;
# this script never writes expected/.
set -euo pipefail

cd "$(dirname "$0")/../../.."
root=$(pwd)

# shellcheck source=../../../source-verification/pin.env
. source-verification/pin.env

d=Zigolean/ReleaseFast/Differential
src=${LEAN_LLVM_SRC:-${LEAN_LLVM_SRC_DEFAULT:-/tmp/llvm-json}}
zig=${ZIG:-${ZIG_DEFAULT:-/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig}}
out=${R6_OUT:-/tmp/r6-differential-out}
table=$d/cases.tsv
manifest=source-verification/SHA256SUMS

die() { printf 'run: %s\n' "$*" >&2; exit 1; }

[ -d "$src/kernel/json" ] ||
  die "pinned kernel source not found at $src (set LEAN_LLVM_SRC to the extracted R1 archive)"
[ -x "$zig" ] ||
  die "pinned Zig 0.17.1 not found at $zig (set ZIG, or realise /nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1 with nix-store --realise)"
[ -f "$manifest" ] || die "missing $manifest"
[ -f "$table" ] || die "missing $table"
command -v lean >/dev/null 2>&1 || die "lean not found on PATH"
command -v lake >/dev/null 2>&1 || die "lake not found on PATH"

# --- C compiler selection ----------------------------------------------------
if command -v clang >/dev/null 2>&1; then
  cc_cmd=(clang); cc_kind=clang
elif command -v leanc >/dev/null 2>&1; then
  cc_cmd=(leanc); cc_kind=leanc
else
  cc_cmd=("$zig" cc); cc_kind=zig-cc
fi
"${cc_cmd[@]}" --version >/dev/null 2>&1 || die "C compiler ${cc_cmd[0]} does not run"

mkdir -p "$out/obj"

# --- pinned source manifest --------------------------------------------------
pin_rows=$(awk '$2 ~ /^kernel\/json\//' "$manifest" | wc -l)
[ "$pin_rows" -gt 0 ] || die "no kernel/json rows in $manifest"
( cd "$src" && awk '$2 ~ /^kernel\/json\//' "$root/$manifest" | sha256sum -c --strict - ) \
  > "$out/pin-check.txt" 2>&1 || { cat "$out/pin-check.txt" >&2; die "pinned source hash mismatch"; }
printf 'pin: commit=%s root=%s kernel_rows=%s verified\n' \
  "$LEAN_LLVM_COMMIT" "$src" "$pin_rows"

# --- R1 SourcePin file hashes ------------------------------------------------
pin_paths=(
  "kernel/json/zig/walk.zig"
  "kernel/json/zig/walk_matched.zig"
  "kernel/json/tape_flat.c"
  "kernel/json/tape_abi.c"
  "kernel/json/zig/c_helpers.c"
  "kernel/json/zig/build.sh"
)
pin_hashes=(
  "586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845"
  "0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5"
  "e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016"
  "409ce2b2ee0e351ca2ab01b30260ac8899cb93bbc6e9d439b6ddf7e73f0705a5"
  "8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394"
  "1f0bdf118300ba283e6398102b2f9955646f9b76a6cdc239dae012ce1d19f5ba"
)
for i in "${!pin_paths[@]}"; do
  got=$(sha256sum "$src/${pin_paths[$i]}" | cut -d' ' -f1)
  [ "$got" = "${pin_hashes[$i]}" ] ||
    die "R1 SourcePin mismatch for ${pin_paths[$i]}: $got"
done
sums_sha=$(sha256sum "$manifest" | cut -d' ' -f1)
[ "$sums_sha" = "2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19" ] ||
  die "R1 SourcePin mismatch for the manifest: $sums_sha"
printf 'pin: R1 SourcePin file hashes verified (%s files + manifest)\n' "${#pin_paths[@]}"

# --- corpus identity ---------------------------------------------------------
corpus_rows=0
while IFS=$'\t' read -r name path cls depth bytes sha; do
  case $name in \#*|name|'') continue ;; esac
  [ -f "$path" ] || die "missing corpus document $path"
  got_bytes=$(wc -c < "$path")
  got_sha=$(sha256sum "$path" | cut -d' ' -f1)
  [ "$got_bytes" = "$bytes" ] ||
    die "corpus length mismatch case=$name bytes=$got_bytes want=$bytes"
  [ "$got_sha" = "$sha" ] || die "corpus sha256 mismatch case=$name"
  corpus_rows=$((corpus_rows + 1))
done < "$table"
printf 'corpus: %s rows verified (bytes and sha256)\n' "$corpus_rows"

# --- build the stock Zig walk object -----------------------------------------
walk_cmd=("$zig" build-obj "$src/kernel/json/zig/walk_matched.zig"
  -target "$ZIG_TARGET" -mcpu "$ZIG_MCPU" -O "$ZIG_OPT" -fPIC -fcompiler-rt
  -I "$src/kernel/json" -femit-bin="$out/walk_matched.o")
"${walk_cmd[@]}"
walk_sha=$(sha256sum "$out/walk_matched.o" | cut -d' ' -f1)
printf 'build: walk_matched.o sha256=%s\n' "$walk_sha"

# --- compile the pinned C staging and the driver -----------------------------
cflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
  -falign-functions=64 -I "$src/kernel/json")
compile() {
  local obj=$1 unit=$2
  shift 2
  "${cc_cmd[@]}" "${cflags[@]}" "$@" -c "$unit" -o "$out/obj/$obj"
}

compile driver.o "$d/Driver.c"
compile tape_flat.o "$src/kernel/json/tape_flat.c" \
  -DFLAT_DUMP_IR \
  -DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 \
  -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1 \
  -DFLAT_WALK_NOPOL=record_walk_nopol \
  -DFLAT_WALK_POL=record_walk_pol \
  -DFLAT_WALK_EMPTY=record_walk_empty
compile entry.o "$src/kernel/json/entry.c"
compile escape.o "$src/kernel/json/escape.c"
compile utf8.o "$src/kernel/json/utf8.c"
compile s1_block.o "$src/kernel/json/s1_block.c"
compile tape_native.o "$src/kernel/json/tape_native.c"
compile c_helpers.o "$src/kernel/json/zig/c_helpers.c"

link_cmd=("${cc_cmd[@]}" -Wl,--no-undefined -o "$out/r6-driver"
  "$out/obj/driver.o" "$out/obj/tape_flat.o" "$out/obj/entry.o"
  "$out/obj/escape.o" "$out/obj/utf8.o" "$out/obj/s1_block.o"
  "$out/obj/tape_native.o" "$out/obj/c_helpers.o" "$out/walk_matched.o")
"${link_cmd[@]}"
driver_sha=$(sha256sum "$out/r6-driver" | cut -d' ' -f1)
printf 'build: r6-driver sha256=%s\n' "$driver_sha"

# --- observe both sides ------------------------------------------------------
"$out/r6-driver" --cases "$table" --dump "$out/stage.dump" > "$out/native.obs"
printf 'run: native.obs sha256=%s\n' "$(sha256sum "$out/native.obs" | cut -d' ' -f1)"

if ! lake build Zigolean.ReleaseFast.Differential.ModelRunner \
      > "$out/lake-build.txt" 2>&1; then
  cat "$out/lake-build.txt" >&2
  die "model module build failed"
fi
R6_CASES=$table R6_STAGE=$out/stage.dump \
  lake env lean --run "$d/ModelRunner.lean" > "$out/model.obs"
printf 'run: model.obs sha256=%s\n' "$(sha256sum "$out/model.obs" | cut -d' ' -f1)"

export R6_CASES=$table R6_NATIVE=$out/native.obs R6_MODEL=$out/model.obs
export R6_STAGE=$out/stage.dump R6_COMPARE=$d/expected/comparisons.tsv
bash "$d/compare.sh" | tee "$out/compare.txt"

# --- deterministic metadata --------------------------------------------------
sha_of() { sha256sum "$1" | cut -d' ' -f1; }

used_kernel=$(
  printf '%s\n' \
    kernel/json/entry.c \
    kernel/json/entry.h \
    kernel/json/escape.c \
    kernel/json/escape.h \
    kernel/json/s1_block.c \
    kernel/json/s1_block.h \
    kernel/json/s1_block_impl.h \
    kernel/json/stage2.c \
    kernel/json/stage2.h \
    kernel/json/tape_bodyscan.h \
    kernel/json/tape_flat.c \
    kernel/json/tape_flat.h \
    kernel/json/tape_native.c \
    kernel/json/tape_native.h \
    kernel/json/tape_pos.h \
    kernel/json/tape_sink.h \
    kernel/json/tape_walk.c \
    kernel/json/utf8.c \
    kernel/json/utf8.h \
    kernel/json/zig/walk.zig \
    kernel/json/zig/walk_matched.zig \
    kernel/json/zig/c_helpers.c
)

declare -A dump_line_by_name=()
while IFS=$'\t' read -r f1 name _rest; do
  [ "$f1" = "case" ] || continue
  dump_line_by_name[$name]=$f1$'\t'$name$'\t'$_rest
done < "$out/stage.dump"

field_of() { # line key
  printf '%s\n' "$1" | tr '\t' '\n' | awk -F= -v k="$2" '$1 == k { print $2; exit }'
}

counts_total=0; counts_accept=0; counts_reject=0; counts_limit=0; counts_stage=0
arm_empty=0; arm_nopol=0; arm_pol=0; arm_none=0

{
  printf 'metadata.version 1\n'
  printf 'source.commit %s\n' "$LEAN_LLVM_COMMIT"
  printf 'source.branch %s\n' "$LEAN_LLVM_BRANCH"
  printf 'source.root %s\n' "$src"
  printf 'source.manifest.sha256 %s\n' "$sums_sha"
  printf 'source.manifest.kernel_rows %s\n' "$pin_rows"
  printf 'source.pin.walk %s\n' "${pin_hashes[0]}"
  printf 'source.pin.walk_matched %s\n' "${pin_hashes[1]}"
  printf 'source.pin.tape_flat %s\n' "${pin_hashes[2]}"
  printf 'source.pin.tape_abi %s\n' "${pin_hashes[3]}"
  printf 'source.pin.c_helpers %s\n' "${pin_hashes[4]}"
  printf 'source.pin.build_sh %s\n' "${pin_hashes[5]}"
  printf 'source.pin.sums %s\n' "$sums_sha"
  printf 'source.pin.archive.recorded_sha256 64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc\n'
  outside=$(awk '$2 !~ /^kernel\/json\// { print $2 }' "$manifest" |
    while IFS= read -r p; do [ -e "$src/$p" ] || printf '%s,' "$p"; done)
  printf 'source.manifest.outside_tree %s\n' "${outside:-none}"
  while IFS= read -r path; do
    printf 'source.sha256 %s %s\n' "$path" "$(sha_of "$src/$path")"
  done <<< "$used_kernel"
  for f in Driver.c ModelRunner.lean PolicyFold.lean cases.tsv compare.sh run.sh checks/verify.sh expected/comparisons.tsv; do
    printf 'source.sha256 %s %s\n' "$d/$f" "$(sha_of "$d/$f")"
  done

  printf 'tool.lean.path %s\n' "$(command -v lean)"
  printf 'tool.lean.version %s\n' "$(lean --version | head -n1)"
  printf 'tool.lake.path %s\n' "$(command -v lake)"
  printf 'tool.cc.kind %s\n' "$cc_kind"
  printf 'tool.cc.path %s\n' "$(command -v "${cc_cmd[0]}")"
  printf 'tool.cc.version %s\n' "$("${cc_cmd[@]}" --version | head -n1)"
  printf 'tool.zig.path %s\n' "$zig"
  printf 'tool.zig.version %s\n' "$("$zig" version)"

  printf 'build.command.walk %s\n' "${walk_cmd[*]}"
  printf 'build.walk.object_sha256 %s\n' "$walk_sha"
  printf 'build.command.cflags %s\n' "${cflags[*]}"
  printf 'build.command.cc %s\n' "${link_cmd[*]}"
  printf 'build.command.compile %s %s -c <unit> -o %s/obj/<object>\n' "${cc_cmd[*]}" "${cflags[*]}" "$out"
  printf 'build.command.tape_flat %s %s -DFLAT_DUMP_IR -DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1 -DFLAT_WALK_NOPOL=record_walk_nopol -DFLAT_WALK_POL=record_walk_pol -DFLAT_WALK_EMPTY=record_walk_empty -c %s/kernel/json/tape_flat.c -o %s/obj/tape_flat.o\n' "${cc_cmd[*]}" "${cflags[*]}" "$src" "$out"
  printf 'build.units Driver.c tape_flat.c(FLAT_DUMP_IR,FLAT_INLINE_S1=1,FLAT_ESCLIST_GATE=1,FLAT_ASCII_UTF8_SKIP=1,FLAT_EMIT_AUTO=1,FLAT_EMPTY_WALK=1,FLAT_WALK_NOPOL=record_walk_nopol,FLAT_WALK_POL=record_walk_pol,FLAT_WALK_EMPTY=record_walk_empty) entry.c escape.c utf8.c s1_block.c tape_native.c zig/c_helpers.c walk_matched.zig\n'
  printf 'build.driver.sha256 %s\n' "$driver_sha"
  printf 'build.command.model lake build Zigolean.ReleaseFast.Differential.ModelRunner\n'
  printf 'build.model.source.sha256 %s\n' "$(sha_of "$d/ModelRunner.lean")"
  printf 'run.command.driver %s --cases %s --dump %s\n' "$out/r6-driver" "$table" "$out/stage.dump"
  printf 'run.command.model R6_CASES=%s R6_STAGE=%s lake env lean --run %s\n' "$table" "$out/stage.dump" "$d/ModelRunner.lean"
  printf 'run.command.compare R6_NATIVE=%s R6_MODEL=%s R6_STAGE=%s R6_COMPARE=%s bash %s\n' \
    "$out/native.obs" "$out/model.obs" "$out/stage.dump" "$d/expected/comparisons.tsv" "$d/compare.sh"

  while IFS=$'\t' read -r name path cls depth bytes sha; do
    case $name in \#*|name|'') continue ;; esac
    printf 'corpus.case %s class=%s depth=%s bytes=%s sha256=%s\n' \
      "$name" "$cls" "$depth" "$bytes" "$sha"
    counts_total=$((counts_total + 1))
    case $cls in
      accept) counts_accept=$((counts_accept + 1)) ;;
      reject) counts_reject=$((counts_reject + 1)) ;;
      limit) counts_limit=$((counts_limit + 1)) ;;
      stage) counts_stage=$((counts_stage + 1)) ;;
    esac
    line=${dump_line_by_name[$name]:-}
    if [ -n "$line" ]; then
      n=$(field_of "$line" n); nep=$(field_of "$line" nep)
      nxp=$(field_of "$line" nxp); anyhi=$(field_of "$line" anyhi)
      hasxp=$(field_of "$line" hasxp); arm=$(field_of "$line" arm)
      vpolicy=$(field_of "$line" vpolicy); export=$(field_of "$line" export)
      case $arm in
        empty) cfg="1,1,0,1,1" ;;
        nopol|pol) cfg="1,0,1,1,1" ;;
        *) cfg="-" ;;
      esac
      stage=dumped
    else
      n=$bytes; nep=0; nxp=0; anyhi=0; hasxp=0
      arm=none; vpolicy=none; export=none; cfg="-"; stage=refused
    fi
    if [ "$depth" -lt 520 ]; then eff=$depth; else eff=520; fi
    printf 'entry.case %s class=%s arm=%s export=%s cfg=%s runtime_policy=%s depth=%s effective_depth=%s n=%s nep=%s nxp=%s any_hi=%s has_xp=%s stage=%s\n' \
      "$name" "$cls" "$arm" "$export" "$cfg" "$vpolicy" "$depth" "$eff" "$n" "$nep" "$nxp" "$anyhi" "$hasxp" "$stage"
    case $arm in
      empty) arm_empty=$((arm_empty + 1)) ;;
      nopol) arm_nopol=$((arm_nopol + 1)) ;;
      pol) arm_pol=$((arm_pol + 1)) ;;
      none) arm_none=$((arm_none + 1)) ;;
    esac
  done < "$table"

  printf 'observation.native.sha256 %s\n' "$(sha_of "$out/native.obs")"
  printf 'observation.model.sha256 %s\n' "$(sha_of "$out/model.obs")"
  printf 'observation.stage.dump.sha256 %s\n' "$(sha_of "$out/stage.dump")"
  printf 'observation.compare.sha256 %s\n' "$(sha_of "$out/compare.txt")"
  printf 'corpus.cases %s\n' "$counts_total"
  printf 'corpus.accept %s\n' "$counts_accept"
  printf 'corpus.reject %s\n' "$counts_reject"
  printf 'corpus.limit %s\n' "$counts_limit"
  printf 'corpus.stage %s\n' "$counts_stage"
  printf 'arm.empty %s\n' "$arm_empty"
  printf 'arm.nopol %s\n' "$arm_nopol"
  printf 'arm.pol %s\n' "$arm_pol"
  printf 'arm.none %s\n' "$arm_none"
  printf 'compare.summary %s\n' "$(grep '^compare:' "$out/compare.txt" | tail -n1)"
} > "$out/metadata.txt"

printf 'run: wrote %s (native %s, model %s)\n' "$out/metadata.txt" \
  "$(sha_of "$out/native.obs")" "$(sha_of "$out/model.obs")"
