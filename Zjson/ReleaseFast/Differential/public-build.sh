#!/usr/bin/env bash
# Build the ReleaseFast public-entry archive and the two executables.
#
#   bash Zigolean/ReleaseFast/Differential/public-build.sh
#
# The archive is the R7 composition: the pinned baseline archive at
# `FLAT_VALIDATE=1` (13 members), with `tape_abi.o` removed and
# `tape_abi_zig.o tape_flat_zig.o c_helpers.o walk_fast.o` added, so the
# adapter is the `TAPE_ABI_ZIG=1` translation unit and the linked producer is
# the Zig walk.  It is built outside `expected-public/` and never written to the
# repository's tracked record.
#
# Inputs: LEAN_LLVM_SRC (default /tmp/pinned-kernel, the pinned 89250da kernel
# tree), ZIG (default the pinned 0.17.1 store path), CC (default `leanc`).
# The build is driven from the repository root; `lean`, `lake`, `leanc`, `ar`,
# `nm`, `objdump` and `readelf` must be on PATH (the remote lane exports the
# pinned store paths).
set -euo pipefail

cd "$(dirname "$0")/../../.."
root=$(pwd)

d=Zigolean/ReleaseFast/Differential
src=${LEAN_LLVM_SRC:-/tmp/pinned-kernel}
zig=${ZIG:-/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig}
cc=${CC:-leanc}
out=.lake/build/releasefast-public
ctl=.lake/build/releasefast-public-control
record=${PUBLIC_RUN_OUT:-/tmp/releasefast-public-out}
manifest=source-verification/SHA256SUMS
table=$d/public-cases.tsv

die() { printf 'public-build: %s\n' "$*" >&2; exit 1; }

[ -d "$src/kernel/json" ] ||
  die "pinned kernel source not found at $src (set LEAN_LLVM_SRC)"
[ -d "$src/kernel/json/zig" ] ||
  die "pinned kernel tree has no kernel/json/zig (need the 89250da tree)"
[ -f "$src/kernel/json/zig/walk_matched.zig" ] ||
  die "missing $src/kernel/json/zig/walk_matched.zig"
grep -q 'TAPE_ABI_ZIG' "$src/kernel/json/tape_abi.c" ||
  die "$src/kernel/json/tape_abi.c has no TAPE_ABI_ZIG selection"
[ -x "$zig" ] || die "pinned Zig not found at $zig (set ZIG)"
[ -f "$manifest" ] || die "missing $manifest"
[ -f "$table" ] || die "missing $table"
[ -f "$d/PublicEntryRunner.lean" ] || die "missing the public-entry runner"
[ -f "$d/PublicEntryProducerControl.lean" ] || die "missing the producer control"
[ -f "$d/controls/fake_producer.c" ] || die "missing the fake producer"
for t in lean lake leanc ar nm objdump readelf sha256sum awk; do
  command -v "$t" >/dev/null 2>&1 || die "$t not found on PATH"
done

# --- pinned source manifest --------------------------------------------------
pin_rows=$(awk '$2 ~ /^kernel\/json\//' "$manifest" | wc -l)
[ "$pin_rows" -gt 0 ] || die "no kernel/json rows in $manifest"
( cd "$src" && awk '$2 ~ /^kernel\/json\//' "$root/$manifest" \
    | sha256sum -c --strict - ) >/dev/null ||
  die "pinned kernel source hash mismatch at $src"
printf 'public-build: pinned kernel rows verified=%s at %s\n' "$pin_rows" "$src"

mkdir -p "$out/obj" "$ctl" "$record"
rm -f "$out"/obj/*.o "$out/libnative_tape_baseline.a" "$out/libnative_tape_zig.a"
rm -f .lake/build/bin/zigolean-releasefast-entry-check
rm -f .lake/build/bin/zigolean-releasefast-entry-producer-control

# --- flags -------------------------------------------------------------------
kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$src/kernel/json")
read -r -a leanflags <<< "$(leanc --print-cflags)"

# --- baseline objects (pinned probes/bench/native-tape.sh recipe) ------------
for f in s1_block entry escape utf8 tape_native; do
  "$cc" "${kflags[@]}" -c "$src/kernel/json/$f.c" -o "$out/obj/$f.o"
done

"$cc" "${kflags[@]}" -DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 \
  -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1 \
  -DFLAT_EMIT_POS8=0 \
  -c "$src/kernel/json/tape_flat.c" -o "$out/obj/tape_flat.o"

"$cc" "${kflags[@]}" -DFLAT_ENTRY_NAME=leanllvm_json_tape_flat_delivery \
  -DFLAT_WALK_NOPOL=leanllvm_json_walk_flat_delivery_nopol \
  -DFLAT_WALK_POL=leanllvm_json_walk_flat_delivery_pol \
  -DFLAT_INLINE_S1=1 -DFLAT_ABLATE_ESCLIST=1 -DFLAT_ASCII_UTF8_SKIP=1 \
  -c "$src/kernel/json/tape_flat.c" -o "$out/obj/tape_flat_delivery.o"

walkflags=(-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=1 \
  -DFLAT_BODYVAL_TABLE=1 -DFLAT_PADDED_BASE=1 -DFLAT_FAST_NUM=1 \
  -DFLAT_RUNTIME_NOESC=0)

"$cc" "${kflags[@]}" "${walkflags[@]}" \
  -DFLAT_WALK_NAME=leanllvm_json_walk_flat_nopol \
  -DFLAT_STAGE2_NAME=stage2_flat_nopol -DFLAT_POLICY=0 \
  -c "$src/kernel/json/tape_flat_walk.c" -o "$out/obj/tape_flat_walk_nopol.o"
"$cc" "${kflags[@]}" "${walkflags[@]}" \
  -DFLAT_WALK_NAME=leanllvm_json_walk_flat_pol \
  -DFLAT_STAGE2_NAME=stage2_flat_pol -DFLAT_POLICY=1 \
  -c "$src/kernel/json/tape_flat_walk.c" -o "$out/obj/tape_flat_walk_pol.o"
"$cc" "${kflags[@]}" "${walkflags[@]}" -DFLAT_POLICY=0 \
  -DFLAT_WALK_SECTION=1 -DFLAT_WALK_ALIGN=4096 \
  -c "$src/kernel/json/tape_flat_walk_empty.c" -o "$out/obj/tape_flat_walk_empty.o"

delwalk=(-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=1 \
  -DFLAT_NO_ESCLIST=1 -DFLAT_ABLATE_NUMVAL=1)
"$cc" "${kflags[@]}" "${delwalk[@]}" \
  -DFLAT_WALK_NAME=leanllvm_json_walk_flat_delivery_nopol \
  -DFLAT_STAGE2_NAME=stage2_flat_delivery_nopol -DFLAT_POLICY=0 \
  -c "$src/kernel/json/tape_flat_walk.c" -o "$out/obj/tape_flat_walk_delivery_nopol.o"
"$cc" "${kflags[@]}" "${delwalk[@]}" \
  -DFLAT_WALK_NAME=leanllvm_json_walk_flat_delivery_pol \
  -DFLAT_STAGE2_NAME=stage2_flat_delivery_pol -DFLAT_POLICY=1 \
  -c "$src/kernel/json/tape_flat_walk.c" -o "$out/obj/tape_flat_walk_delivery_pol.o"

"$cc" -O2 -march=x86-64-v3 -mpclmul -std=gnu11 "${leanflags[@]}" \
  -I "$src/kernel/json" \
  -c "$src/kernel/json/tape_abi.c" -o "$out/obj/tape_abi.o"

baseline_members=(s1_block entry escape utf8 tape_native tape_flat
  tape_flat_delivery tape_flat_walk_nopol tape_flat_walk_pol
  tape_flat_walk_empty tape_flat_walk_delivery_nopol
  tape_flat_walk_delivery_pol tape_abi)
baseline_args=()
for m in "${baseline_members[@]}"; do baseline_args+=("$out/obj/$m.o"); done
ar rcs "$out/libnative_tape_baseline.a" "${baseline_args[@]}"
baseline_arg_text="${baseline_args[*]}"

# --- Zig producer and the TAPE_ABI_ZIG adapter ------------------------------
"$zig" build-obj "$src/kernel/json/zig/walk_matched.zig" \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt -I "$src/kernel/json" \
  -femit-bin="$out/obj/walk_fast.o"

"$cc" "${kflags[@]}" -c "$src/kernel/json/zig/c_helpers.c" \
  -o "$out/obj/c_helpers.o"

"$cc" "${kflags[@]}" -DFLAT_ENTRY_NAME=leanllvm_json_tape_flat_zig \
  -DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 \
  -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1 \
  -DFLAT_WALK_NOPOL=leanllvm_json_zig_walk_val_nopol \
  -DFLAT_WALK_POL=leanllvm_json_zig_walk_val_pol \
  -DFLAT_WALK_EMPTY=leanllvm_json_zig_walk_empty \
  -c "$src/kernel/json/tape_flat.c" -o "$out/obj/tape_flat_zig.o"

"$cc" -O2 -march=x86-64-v3 -mpclmul -std=gnu11 "${leanflags[@]}" \
  -I "$src/kernel/json" -DTAPE_ABI_ZIG=1 \
  -c "$src/kernel/json/tape_abi.c" -o "$out/obj/tape_abi_zig.o"

cp "$out/libnative_tape_baseline.a" "$out/libnative_tape_zig.a"
ar d "$out/libnative_tape_zig.a" tape_abi.o
ar rcs "$out/libnative_tape_zig.a" "$out/obj/tape_abi_zig.o" \
  "$out/obj/tape_flat_zig.o" "$out/obj/c_helpers.o" "$out/obj/walk_fast.o"

# --- the executables ---------------------------------------------------------
"$cc" "${leanflags[@]}" -c "$d/controls/fake_producer.c" -o "$ctl/fake_producer.o"

if ! lake build > "$out/lake-build.txt" 2>&1; then
  cat "$out/lake-build.txt" >&2
  die "lake build failed"
fi
if ! lake build zigolean-releasefast-entry-check \
      zigolean-releasefast-entry-producer-control \
      > "$out/lake-exe-build.txt" 2>&1; then
  cat "$out/lake-exe-build.txt" >&2
  die "lake build of the public-entry executables failed"
fi

entry=.lake/build/bin/zigolean-releasefast-entry-check
control=.lake/build/bin/zigolean-releasefast-entry-producer-control
[ -x "$entry" ] || die "missing $entry"
[ -x "$control" ] || die "missing $control"

# --- deterministic metadata --------------------------------------------------
sha_of() { sha256sum "$1" | cut -d' ' -f1; }
cpu_model=$(awk -F': ' '/^model name/ { print $2; exit }' /proc/cpuinfo)
zig_env=$("$zig" env 2>/dev/null | awk -F'"' '/\.target = / { print $2; exit }')

{
  printf 'metadata.version 1\n'
  printf 'source.root %s\n' "$src"
  printf 'source.manifest.sha256 %s\n' "$(sha_of "$manifest")"
  printf 'source.manifest.kernel_rows %s\n' "$pin_rows"
  for path in \
    kernel/json/tape_flat.c kernel/json/tape_flat.h kernel/json/tape_flat_walk.c \
    kernel/json/tape_flat_walk_empty.c kernel/json/tape_abi.c \
    kernel/json/tape_native.c kernel/json/tape_walk.c kernel/json/entry.c \
    kernel/json/escape.c kernel/json/utf8.c kernel/json/s1_block.c \
    kernel/json/zig/walk.zig kernel/json/zig/walk_matched.zig \
    kernel/json/zig/c_helpers.c; do
    printf 'source.sha256 %s %s\n' "$path" "$(sha_of "$src/$path")"
  done
  for f in "$d/public-cases.tsv" "$d/PublicEntryRunner.lean" \
    "$d/PublicEntryProducerControl.lean" "$d/controls/fake_producer.c" \
    "$d/public-build.sh" lakefile.toml; do
    printf 'source.sha256 %s %s\n' "$f" "$(sha_of "$f")"
  done
  printf 'tool.lean.path %s\n' "$(command -v lean)"
  printf 'tool.lean.version %s\n' "$(lean --version | head -n1)"
  printf 'tool.lake.path %s\n' "$(command -v lake)"
  printf 'tool.lake.version %s\n' "$(lake --version | head -n1)"
  printf 'tool.leanc.path %s\n' "$(command -v leanc)"
  printf 'tool.leanc.version %s\n' "$("$cc" --version | head -n1)"
  printf 'tool.lean.cflags %s\n' "$(leanc --print-cflags)"
  printf 'tool.zig.path %s\n' "$zig"
  printf 'tool.zig.version %s\n' "$("$zig" version)"
  printf 'tool.zig.target %s\n' "x86_64-linux-gnu"
  printf 'tool.zig.cpu %s\n' "x86_64_v3+pclmul"
  printf 'tool.zig.mode %s\n' "ReleaseFast"
  printf 'tool.zig.env %s\n' "${zig_env:-unreported}"
  printf 'tool.ar.version %s\n' "$(ar --version | head -n1)"
  printf 'tool.nm.version %s\n' "$(nm --version | head -n1)"
  printf 'tool.objdump.version %s\n' "$(objdump --version | head -n1)"
  printf 'tool.readelf.version %s\n' "$(readelf --version | head -n1)"
  printf 'host.uname %s\n' "$(uname -srm)"
  printf 'host.cpu %s\n' "${cpu_model:-unreported}"
  printf 'build.command.cflags %s\n' "${kflags[*]}"
  printf 'build.command.lean_cflags %s\n' "$(leanc --print-cflags)"
  printf 'build.command.baseline_tape_flat %s %s -DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1 -DFLAT_EMIT_POS8=0 -c %s/kernel/json/tape_flat.c -o %s/obj/tape_flat.o\n' \
    "$cc" "${kflags[*]}" "$src" "$out"
  printf 'build.command.baseline_walk_flags %s\n' "${walkflags[*]}"
  printf 'build.command.baseline_delivery_walk_flags %s\n' "${delwalk[*]}"
  printf 'build.command.tape_flat_delivery %s %s -DFLAT_ENTRY_NAME=leanllvm_json_tape_flat_delivery -DFLAT_WALK_NOPOL=leanllvm_json_walk_flat_delivery_nopol -DFLAT_WALK_POL=leanllvm_json_walk_flat_delivery_pol -DFLAT_INLINE_S1=1 -DFLAT_ABLATE_ESCLIST=1 -DFLAT_ASCII_UTF8_SKIP=1 -c %s/kernel/json/tape_flat.c -o %s/obj/tape_flat_delivery.o\n' \
    "$cc" "${kflags[*]}" "$src" "$out"
  printf 'build.command.tape_abi_baseline %s -O2 -march=x86-64-v3 -mpclmul -std=gnu11 %s -I %s/kernel/json -c %s/kernel/json/tape_abi.c -o %s/obj/tape_abi.o\n' \
    "$cc" "$(leanc --print-cflags)" "$src" "$src" "$out"

  printf 'build.command.walk %s build-obj %s/kernel/json/zig/walk_matched.zig -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I %s/kernel/json -femit-bin=%s/obj/walk_fast.o\n' \
    "$zig" "$src" "$src" "$out"
  printf 'build.command.tape_flat_zig %s %s -DFLAT_ENTRY_NAME=leanllvm_json_tape_flat_zig -DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1 -DFLAT_WALK_NOPOL=leanllvm_json_zig_walk_val_nopol -DFLAT_WALK_POL=leanllvm_json_zig_walk_val_pol -DFLAT_WALK_EMPTY=leanllvm_json_zig_walk_empty -c %s/kernel/json/tape_flat.c -o %s/obj/tape_flat_zig.o\n' \
    "$cc" "${kflags[*]}" "$src" "$out"
  printf 'build.command.tape_abi_zig %s -O2 -march=x86-64-v3 -mpclmul -std=gnu11 %s -I %s/kernel/json -DTAPE_ABI_ZIG=1 -c %s/kernel/json/tape_abi.c -o %s/obj/tape_abi_zig.o\n' \
    "$cc" "$(leanc --print-cflags)" "$src" "$src" "$out"
  printf 'build.command.archive_baseline ar rcs %s/libnative_tape_baseline.a %s\n' \
    "$out" "$baseline_arg_text"
  printf 'build.command.archive_zig cp %s/libnative_tape_baseline.a %s/libnative_tape_zig.a && ar d %s/libnative_tape_zig.a tape_abi.o && ar rcs %s/libnative_tape_zig.a %s/obj/tape_abi_zig.o %s/obj/tape_flat_zig.o %s/obj/c_helpers.o %s/obj/walk_fast.o\n' \
    "$out" "$out" "$out" "$out" "$out" "$out" "$out" "$out"
  printf 'build.command.fake_producer %s %s -c %s/controls/fake_producer.c -o %s/fake_producer.o\n' \
    "$cc" "$(leanc --print-cflags)" "$d" "$ctl"
  printf 'build.command.lake lake build && lake build zigolean-releasefast-entry-check zigolean-releasefast-entry-producer-control\n'
  printf 'build.moreLinkArgs.entry %s\n' ".lake/build/releasefast-public/libnative_tape_zig.a"
  printf 'build.moreLinkArgs.control %s\n' ".lake/build/releasefast-public-control/fake_producer.o"
  printf 'archive.baseline.path %s/libnative_tape_baseline.a\n' "$out"
  printf 'archive.baseline.sha256 %s\n' "$(sha_of "$out/libnative_tape_baseline.a")"
  printf 'archive.baseline.members %s\n' "$(ar t "$out/libnative_tape_baseline.a" | paste -sd, -)"
  printf 'archive.zig.path %s/libnative_tape_zig.a\n' "$out"
  printf 'archive.zig.sha256 %s\n' "$(sha_of "$out/libnative_tape_zig.a")"
  printf 'archive.zig.members %s\n' "$(ar t "$out/libnative_tape_zig.a" | paste -sd, -)"
  for m in "${baseline_members[@]}"; do
    printf 'object.sha256 %s.o %s\n' "$m" "$(sha_of "$out/obj/$m.o")"
  done
  for m in tape_abi_zig tape_flat_zig c_helpers walk_fast; do
    printf 'object.sha256 %s.o %s\n' "$m" "$(sha_of "$out/obj/$m.o")"
  done
  printf 'linkselection.tape_abi_zig.undefined %s\n' \
    "$(nm -u "$out/obj/tape_abi_zig.o" | awk '{print $NF}' | paste -sd, -)"
  printf 'linkselection.tape_abi_zig.relocations %s\n' \
    "$(objdump -r "$out/obj/tape_abi_zig.o" | awk '$3 ~ /leanllvm_json_tape_flat_zig|leanllvm_json_tape_flat_delivery/ { print $3 }' | sort -u | paste -sd, -)"
  printf 'linkselection.tape_flat_zig.undefined %s\n' \
    "$(nm -u "$out/obj/tape_flat_zig.o" | awk '{print $NF}' | paste -sd, -)"
  printf 'linkselection.tape_flat_zig.relocations %s\n' \
    "$(objdump -r "$out/obj/tape_flat_zig.o" | awk '$3 ~ /^leanllvm_json_tape(-0x[0-9a-f]+)?$/ { print $3 }' | sort -u | paste -sd, -)"
  printf 'exe.entry.path %s\n' "$entry"
  printf 'exe.entry.sha256 %s\n' "$(sha_of "$entry")"
  printf 'exe.control.path %s\n' "$control"
  printf 'exe.control.sha256 %s\n' "$(sha_of "$control")"
  for sym in leanllvm_json_tape_native leanllvm_json_tape_native_delivery \
    leanllvm_json_tape_flat_zig leanllvm_json_zig_walk_val_nopol \
    leanllvm_json_zig_walk_val_pol leanllvm_json_zig_walk_empty \
    leanllvm_json_tape llzig_string_body llzig_gap_recover llzig_body_scan \
    llzig_source_offset llzig_validate_body; do
    printf 'exe.entry.symbol %s %s\n' "$sym" \
      "$(nm "$entry" | awk -v s="$sym" '$3 == s { print $2; exit }')"
  done
  printf 'exe.entry.undefined %s\n' \
    "$(nm -u "$entry" | awk '{print $NF}' | sort -u | paste -sd, -)"
  printf 'linkselection.c_helpers.definitions %s\n' \
    "$(nm "$out/obj/c_helpers.o" | awk '$2 ~ /^[TtRr]$/ && $3 ~ /^llzig_/ { print $3 }' | sort | paste -sd, -)"
  printf 'exe.entry.needed %s\n' \
    "$(readelf -d "$entry" | sed -n 's/.*Shared library: \[\(.*\)\]/\1/p' | paste -sd, -)"
} > "$record/metadata.txt"

printf 'public-build: archive=%s exe=%s\n' \
  "$(sha_of "$out/libnative_tape_zig.a")" "$(sha_of "$entry")"
printf 'public-build: metadata written to %s\n' "$record/metadata.txt"
