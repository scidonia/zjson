#!/usr/bin/env bash
# Build the public-entry baseline and the Zig-defined entry beside it.
#
#   bash Zigolean/ReleaseFast/Differential/public-build-zig-entry.sh
#
# The pinned object set, flags and archive composition are
# `public-build.sh`'s.  This script builds the baseline archive and executable
# first and preserves them under `$out/baseline/`, then links a second
# executable in which `leanllvm_json_tape_native` is defined by
# `Zigolean/ReleaseFast/Export/tape_native.zig` instead of the pinned
# `tape_abi.c` adapter.  The entry unit is
# `Zigolean/ReleaseFast/Export/tape_entry.zig`: the five
# `leanllvm_json_entry_*` symbols are Zig, and the pinned `entry.o` is dropped
# from the candidate archive while the baseline archive keeps it.  The export
# boundary above the staging is `tape_native.zig`'s, and the whole staging is
# now Zig: `leanllvm_json_tape_flat_zig` is defined by `tape_flat.zig`'s
# `staging_zig.o`, and the pinned C staging object `tape_flat_zig.o` is
# dropped from the candidate archive.  The C and baseline archives keep it.
# The escape-position list is Zig too: `leanllvm_json_escape_list` is
# `tape_escape.zig`'s `escape_zig.o`, and the pinned `escape.o` is dropped from
# the candidate archive.  The general producer is Zig as well: `tape_fallback.zig`
# defines `leanllvm_json_tape` and ports the expander inside that object, so the
# pinned `tape_native.o` and the renamed `escape_candidate.o` are both dropped
# and no archive member defines `leanllvm_json_escape_expand`.
#
# Only the two public-entry executable targets are built (the whole library is
# not), and only this repository's untracked build directory and `$out` are
# written.  The pinned kernel tree at `$LEAN_LLVM_SRC` is read, never edited.
#
# Environment: LEAN_LLVM_SRC (default /tmp/pinned-kernel), ZIG, CC, and
# PUBLIC_RUN_OUT (default /tmp/releasefast-public-out).
set -euo pipefail

cd "$(dirname "$0")/../../.."
root=$(pwd)

d=Zigolean/ReleaseFast/Differential
zsrc=Zigolean/ReleaseFast/Export/tape_native.zig
entryzsrc=Zigolean/ReleaseFast/Export/tape_entry.zig
stagingzsrc=Zigolean/ReleaseFast/Export/tape_flat.zig
escapezsrc=Zigolean/ReleaseFast/Export/tape_escape.zig
s1zsrc=Zigolean/ReleaseFast/Export/tape_s1.zig
utf8zsrc=Zigolean/ReleaseFast/Export/tape_utf8.zig
helperszsrc=Zigolean/ReleaseFast/Export/tape_helpers.zig
fallbackzsrc=Zigolean/ReleaseFast/Export/tape_fallback.zig
src=${LEAN_LLVM_SRC:-/tmp/pinned-kernel}
zig=${ZIG:-/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig}
cc=${CC:-leanc}
out=.lake/build/releasefast-public
base=$out/baseline
ctl=.lake/build/releasefast-public-control
record=${PUBLIC_RUN_OUT:-/tmp/releasefast-public-zig-entry-out}
manifest=source-verification/SHA256SUMS
entry=.lake/build/bin/zigolean-releasefast-entry-check
control=.lake/build/bin/zigolean-releasefast-entry-producer-control

die() { printf 'public-build-zig-entry: %s\n' "$*" >&2; exit 1; }

[ -d "$src/kernel/json" ] || die "pinned kernel source not found at $src"
[ -x "$zig" ] || die "pinned Zig not found at $zig"
[ -f "$zsrc" ] || die "missing $zsrc"
[ -f "$entryzsrc" ] || die "missing $entryzsrc"
[ -f "$stagingzsrc" ] || die "missing $stagingzsrc"
[ -f "$escapezsrc" ] || die "missing $escapezsrc"
[ -f "$s1zsrc" ] || die "missing $s1zsrc"
[ -f "$utf8zsrc" ] || die "missing $utf8zsrc"
[ -f "$helperszsrc" ] || die "missing $helperszsrc"
[ -f "$fallbackzsrc" ] || die "missing $fallbackzsrc"
[ -f "$manifest" ] || die "missing $manifest"
for t in lean lake leanc ar nm objdump readelf sha256sum awk; do
  command -v "$t" >/dev/null 2>&1 || die "$t not found on PATH"
done

# --- pinned source identity --------------------------------------------------
pin_rows=$(awk '$2 ~ /^kernel\/json\//' "$manifest" | wc -l)
[ "$pin_rows" -gt 0 ] || die "no kernel/json rows in $manifest"
( cd "$src" && awk '$2 ~ /^kernel\/json\//' "$root/$manifest" \
    | sha256sum -c --strict - ) >/dev/null ||
  die "pinned kernel source hash mismatch at $src"
printf 'public-build-zig-entry: pinned kernel rows verified=%s at %s\n' "$pin_rows" "$src"

mkdir -p "$out/obj" "$base" "$ctl" "$record"
rm -f "$out"/obj/*.o "$out"/*.a "$base"/*
rm -f "$entry" "$control"

sha_of() { sha256sum "$1" | cut -d' ' -f1; }

kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
        -falign-functions=64 -I "$src/kernel/json")
read -r -a leanflags <<< "$(leanc --print-cflags)"

# --- the pinned object set (public-build.sh's baseline members) --------------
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

# --- the pinned Zig producer and TAPE_ABI_ZIG adapter (unchanged) ------------
"$zig" build-obj "$src/kernel/json/zig/walk_matched.zig" \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt -I "$src/kernel/json" \
  -femit-bin="$out/obj/walk_fast.o"

"$cc" "${kflags[@]}" -c "$src/kernel/json/zig/c_helpers.c" \
  -o "$out/obj/c_helpers.o"

# The pinned C staging, at the Zig walk's entry names.  It defines
# `leanllvm_json_tape_flat_zig` for the C and baseline archives; the candidate
# archive drops this member for `staging_zig.o`.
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

"$cc" "${leanflags[@]}" -c "$d/controls/fake_producer.c" -o "$ctl/fake_producer.o"

# --- the baseline executable -------------------------------------------------
if ! lake build zigolean-releasefast-entry-check \
      zigolean-releasefast-entry-producer-control \
      > "$out/lake-build-baseline.txt" 2>&1; then
  tail -40 "$out/lake-build-baseline.txt" >&2
  die "lake build of the baseline executables failed"
fi
[ -x "$entry" ] || die "missing baseline $entry"
cp "$entry" "$base/zigolean-releasefast-entry-check"
cp "$out/libnative_tape_zig.a" "$base/libnative_tape_zig.a"
sha256sum "$base/zigolean-releasefast-entry-check" \
  "$base/libnative_tape_zig.a" > "$base/SHA256SUMS"
printf 'public-build-zig-entry: baseline exe=%s\n' \
  "$(cut -d' ' -f1 "$base/SHA256SUMS" | head -n1)"

# --- the Zig entry objects ---------------------------------------------------
"$zig" build-obj "$zsrc" \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt \
  -femit-bin="$out/obj/zig_entry.o"

# The five `entry.h` symbols, replacing the pinned `entry.o`.
"$zig" build-obj "$entryzsrc" \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt \
  -femit-bin="$out/obj/entry_zig.o"

# The whole staging, replacing the pinned `tape_flat_zig.o`.
"$zig" build-obj "$stagingzsrc" \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt \
  -femit-bin="$out/obj/staging_zig.o"

# The escape-position list, replacing the pinned `escape.o`'s list entry.
"$zig" build-obj "$escapezsrc" \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt \
  -femit-bin="$out/obj/escape_zig.o"

# The stage-1 classifier masks, replacing the pinned `s1_block.o`.
"$zig" build-obj "$s1zsrc" \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt \
  -femit-bin="$out/obj/s1_zig.o"

# The UTF-8 validity word, replacing the pinned `utf8.o`.
"$zig" build-obj "$utf8zsrc" \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt \
  -femit-bin="$out/obj/utf8_zig.o"

# The three primitives the Zig walk calls, replacing the pinned `c_helpers.o`.
"$zig" build-obj "$helperszsrc" \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt \
  -femit-bin="$out/obj/helpers_zig.o"

# The general producer, replacing the pinned `tape_native.o` (`tape_native.c`
# including `tape_walk.c`) and the separate expander object.  The expander is
# ported into this unit, so the candidate archive defines no
# `leanllvm_json_escape_expand` and drops `escape_candidate.o`.
"$zig" build-obj "$fallbackzsrc" \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt \
  -femit-bin="$out/obj/fallback_zig.o"

# The pinned adapter is still built, for its delivery entry and for the
# baseline record; only its `leanllvm_json_tape_native` definition is renamed
# so the archive carries one definition of the Lean symbol.
"$cc" -O2 -march=x86-64-v3 -mpclmul -std=gnu11 "${leanflags[@]}" \
  -I "$src/kernel/json" -DTAPE_ABI_ZIG=1 \
  -Dleanllvm_json_tape_native=leanllvm_json_tape_native_c_adapter \
  -c "$src/kernel/json/tape_abi.c" -o "$out/obj/tape_abi_zig_replaced.o"

# --- the candidate archive and executable ------------------------------------
cp "$out/libnative_tape_zig.a" "$out/libnative_tape_zig_entry.a"
ar d "$out/libnative_tape_zig_entry.a" tape_abi_zig.o entry.o tape_flat_zig.o \
  escape.o s1_block.o utf8.o c_helpers.o tape_native.o
ar rcs "$out/libnative_tape_zig_entry.a" "$out/obj/tape_abi_zig_replaced.o" \
  "$out/obj/zig_entry.o" "$out/obj/entry_zig.o" "$out/obj/staging_zig.o" \
  "$out/obj/escape_zig.o" "$out/obj/s1_zig.o" "$out/obj/utf8_zig.o" \
  "$out/obj/helpers_zig.o" "$out/obj/fallback_zig.o"
cp "$out/libnative_tape_zig_entry.a" "$out/libnative_tape_zig.a"

rm -f "$entry" "$control"
if ! lake build zigolean-releasefast-entry-check \
      zigolean-releasefast-entry-producer-control \
      > "$out/lake-build-candidate.txt" 2>&1; then
  tail -40 "$out/lake-build-candidate.txt" >&2
  die "lake build of the candidate executables failed"
fi
[ -x "$entry" ] || die "missing candidate $entry"
cp "$entry" "$out/zigolean-releasefast-entry-check-zig"

# --- reproduce the link from Lake's own response file, with a map -----------
# The rsp lists the objects, the archive and the libraries Lake passed.  The
# relink is accepted as the same link only when its bytes equal the built
# executable.
rsp=.lake/build/bin/zigolean-releasefast-entry-check.rsp
map=$out/entry.map
repro=$out/entry-relink
linkmap_ok=no
if [ -f "$rsp" ] && "$cc" "@$rsp" -o "$repro" -Wl,-Map="$map" \
    > "$out/relink.log" 2>&1; then
  [ "$(sha_of "$repro")" = "$(sha_of "$entry")" ] && linkmap_ok=yes
fi
[ "$linkmap_ok" = yes ] ||
  die "the link map did not reproduce the candidate executable; the symbol selection is unproven"

# --- object and executable provenance ---------------------------------------
native=leanllvm_json_tape_native
prov=$out/provenance
rm -rf "$prov"
mkdir -p "$prov/members"
( cd "$prov/members" && ar x "$root/$out/libnative_tape_zig_entry.a" )

zig_def=$(nm "$prov/members/zig_entry.o" | awk -v s="$native" '$3 == s && !done { print $2; done = 1 }')
[ "$zig_def" = T ] || die "zig_entry.o does not define $native (got '$zig_def')"
if nm "$prov/members/tape_abi_zig_replaced.o" \
    | awk -v s="$native" '$3 == s { found = 1 } END { exit !found }'; then
  die "the renamed adapter object still defines $native"
fi

# The entry unit is Zig: each of `entry.h`'s five symbols is defined once,
# by entry_zig.o, and the pinned C entry member is gone from the archive.
entry_syms=(leanllvm_json_entry_pos8 leanllvm_json_entry_b8 \
            leanllvm_json_entry_b3 leanllvm_json_entry_auto \
            leanllvm_json_entry_table)
if ar t "$out/libnative_tape_zig_entry.a" | grep -qx 'entry.o'; then
  die "the candidate archive still carries entry.o"
fi
for s in "${entry_syms[@]}"; do
  def=$(nm "$prov/members/entry_zig.o" | awk -v s="$s" '$3 == s && !done { print $2; done = 1 }')
  [ "$def" = T ] || die "entry_zig.o does not define $s (got '$def')"
  defined_in=$(for m in "$prov"/members/*.o; do
      nm -g --defined-only "$m" \
        | awk -v s="$s" -v member="$(basename "$m")" \
          '$3 == s && $2 ~ /^[Tt]$/ { print member }'
    done | sort -u | paste -sd, -)
  [ "$defined_in" = "entry_zig.o" ] ||
    die "archive defines $s in '$defined_in', want only entry_zig.o"
done

# The staging is Zig: `leanllvm_json_tape_flat_zig` is defined once, by
# staging_zig.o, and the pinned C staging member is gone from the archive.
staging=leanllvm_json_tape_flat_zig
if ar t "$out/libnative_tape_zig_entry.a" | grep -qx 'tape_flat_zig.o'; then
  die "the candidate archive still carries tape_flat_zig.o"
fi
staging_def=$(nm "$prov/members/staging_zig.o" | awk -v s="$staging" '$3 == s && !done { print $2; done = 1 }')
[ "$staging_def" = T ] || die "staging_zig.o does not define $staging (got '$staging_def')"
staging_in=$(for m in "$prov"/members/*.o; do
    nm -g --defined-only "$m" \
      | awk -v s="$staging" -v member="$(basename "$m")" \
        '$3 == s && $2 ~ /^[Tt]$/ { print member }'
  done | sort -u | paste -sd, -)
[ "$staging_in" = "staging_zig.o" ] ||
  die "archive defines $staging in '$staging_in', want only staging_zig.o"

# The escape-position list is Zig: `leanllvm_json_escape_list` is defined
# once, by escape_zig.o, and the pinned `escape.o` is gone from the archive.
# The expander the fallback's walk reaches is ported inside `fallback_zig.o`;
# no expander object exists.
esc_list=leanllvm_json_escape_list
esc_expand=leanllvm_json_escape_expand
if ar t "$out/libnative_tape_zig_entry.a" | grep -qx 'escape.o'; then
  die "the candidate archive still carries escape.o"
fi
esc_def=$(nm "$prov/members/escape_zig.o" | awk -v s="$esc_list" '$3 == s && !done { print $2; done = 1 }')
[ "$esc_def" = T ] || die "escape_zig.o does not define $esc_list (got '$esc_def')"
esc_in=$(for m in "$prov"/members/*.o; do
    nm -g --defined-only "$m" \
      | awk -v s="$esc_list" -v member="$(basename "$m")" \
        '$3 == s && $2 ~ /^[Tt]$/ { print member }'
  done | sort -u | paste -sd, -)
[ "$esc_in" = "escape_zig.o" ] ||
  die "archive defines $esc_list in '$esc_in', want only escape_zig.o"
# The general producer is Zig: `leanllvm_json_tape` is defined once, by
# fallback_zig.o, the pinned `tape_native.o` is gone from the archive, and no
# member defines the expander -- it is ported inside the fallback object, so
# `escape_candidate.o` is gone too.
tape_sym=leanllvm_json_tape
if ar t "$out/libnative_tape_zig_entry.a" | grep -qx 'tape_native.o'; then
  die "the candidate archive still carries tape_native.o"
fi
if ar t "$out/libnative_tape_zig_entry.a" | grep -qx 'escape_candidate.o'; then
  die "the candidate archive still carries escape_candidate.o"
fi
tape_def=$(nm "$prov/members/fallback_zig.o" | awk -v s="$tape_sym" '$3 == s && !done { print $2; done = 1 }')
[ "$tape_def" = T ] || die "fallback_zig.o does not define $tape_sym (got '$tape_def')"
tape_in=$(for m in "$prov"/members/*.o; do
    nm -g --defined-only "$m" \
      | awk -v s="$tape_sym" -v member="$(basename "$m")" \
        '$3 == s && $2 ~ /^[Tt]$/ { print member }'
  done | sort -u | paste -sd, -)
[ "$tape_in" = "fallback_zig.o" ] ||
  die "archive defines $tape_sym in '$tape_in', want only fallback_zig.o"
exp_in=$(for m in "$prov"/members/*.o; do
    nm -g --defined-only "$m" \
      | awk -v s="$esc_expand" -v member="$(basename "$m")" \
        '$3 == s && $2 ~ /^[Tt]$/ { print member }'
  done | sort -u | paste -sd, -)
[ -z "$exp_in" ] ||
  die "archive defines $esc_expand in '$exp_in', want no definer"

defs=$(for m in "$prov"/members/*.o; do
    nm -g --defined-only "$m" \
      | awk -v s="$native" -v member="$(basename "$m")" \
        '$3 == s && $2 ~ /^[Tt]$/ { print member }'
  done | sort -u | paste -sd, -)
[ "$defs" = "zig_entry.o" ] ||
  die "archive defines $native in '$defs', want only zig_entry.o"
exe_def=$(nm "$entry" | awk -v s="$native" '$3 == s && !done { print $2; done = 1 }')
[ "$exe_def" = T ] || die "candidate executable does not define $native (got '$exe_def')"
[ "$(sha_of "$entry")" != "$(sha_of "$base/zigolean-releasefast-entry-check")" ] ||
  die "candidate executable is byte-identical to the baseline; the link did not rerun"

# The archive's reachable closure from the candidate entry: each member's
# undefined symbols resolved by another member, iterated to a fixed point.
# This is the object-level call graph the link selects, not a link map.
awk 'BEGIN { print "member\tdefinition" }' > "$prov/definitions.tsv"
for m in "$prov"/members/*.o; do
  nm -g --defined-only "$m" | awk -v member="$(basename "$m")" \
    '$2 ~ /^[TtRrDdBbWwUu]$/ && $3 != "" { print member "\t" $3 }'
done >> "$prov/definitions.tsv"

reachable=$prov/reachable.txt
printf 'zig_entry.o\n' > "$reachable"
: > "$prov/closure.undefined"
while :; do
  added=0
  while IFS= read -r m; do
    while IFS= read -r sym; do
      [ -n "$sym" ] || continue
      hit=$(awk -F'\t' -v s="$sym" '$2 == s { print $1; exit }' "$prov/definitions.tsv")
      if [ -n "$hit" ]; then
        if ! grep -qxF "$hit" "$reachable"; then
          printf '%s\n' "$hit" >> "$reachable"
          added=1
        fi
      else
        printf '%s\t%s\n' "$m" "$sym" >> "$prov/closure.undefined"
      fi
    done < <(nm -u "$prov/members/$m" | awk '{ print $NF }')
  done < "$reachable"
  [ "$added" = 1 ] || break
done

# --- metadata ----------------------------------------------------------------
{
  printf 'metadata.version 1\n'
  printf 'candidate.source %s\n' "$zsrc"
  printf 'candidate.source.sha256 %s\n' "$(sha_of "$zsrc")"
  printf 'candidate.entry.source %s\n' "$entryzsrc"
  printf 'candidate.entry.source.sha256 %s\n' "$(sha_of "$entryzsrc")"
  printf 'candidate.staging.source %s\n' "$stagingzsrc"
  printf 'candidate.staging.source.sha256 %s\n' "$(sha_of "$stagingzsrc")"
  printf 'candidate.escape.source %s\n' "$escapezsrc"
  printf 'candidate.escape.source.sha256 %s\n' "$(sha_of "$escapezsrc")"
  printf 'candidate.fallback.source %s\n' "$fallbackzsrc"
  printf 'candidate.fallback.source.sha256 %s\n' "$(sha_of "$fallbackzsrc")"
  printf 'source.root %s\n' "$src"
  printf 'source.manifest.sha256 %s\n' "$(sha_of "$manifest")"
  printf 'source.manifest.kernel_rows %s\n' "$pin_rows"
  printf 'source.manifest.scope kernel/json manifest rows only; entry.c and entry.h are not manifest rows and every compiled translation unit is hashed below\n'
  for f in kernel/json/s1_block.c kernel/json/s1_block.h \
      kernel/json/s1_block_impl.h kernel/json/entry.c kernel/json/entry.h \
      kernel/json/escape.c kernel/json/escape.h \
      kernel/json/utf8.c kernel/json/utf8.h \
      kernel/json/tape_native.c kernel/json/tape_native.h \
      kernel/json/tape_walk.c \
      kernel/json/tape_flat.c kernel/json/tape_flat.h \
      kernel/json/tape_flat_walk.c \
      kernel/json/tape_flat_walk_empty.c kernel/json/tape_abi.c \
      kernel/json/zig/walk_matched.zig kernel/json/zig/walk.zig \
      kernel/json/zig/c_helpers.c; do
    [ -f "$src/$f" ] && printf 'source.sha256 %s %s\n' "$f" "$(sha_of "$src/$f")"
  done
  for f in "$zsrc" "$entryzsrc" "$stagingzsrc" "$escapezsrc" "$s1zsrc" "$utf8zsrc" \
      "$helperszsrc" "$fallbackzsrc" \
      "$0" "$d/checks/verify-zig-entry.sh" \
      "$d/public-cases.tsv" "$d/cases.tsv" "$d/controls/fake_producer.c" \
      lakefile.toml; do
    printf 'source.sha256 %s %s\n' "$f" "$(sha_of "$f")"
  done
  printf 'tool.lean.version %s\n' "$(lean --version | head -n1)"
  printf 'tool.zig.path %s\n' "$zig"
  printf 'tool.zig.version %s\n' "$("$zig" version)"
  printf 'tool.cc %s\n' "$(command -v "$cc")"
  printf 'build.command.baseline_archive ar rcs %s/libnative_tape_baseline.a %s\n' \
    "$out" "${baseline_args[*]}"
  printf 'build.command.zig_entry %s build-obj %s -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -femit-bin=%s/obj/zig_entry.o\n' \
    "$zig" "$zsrc" "$out"
  printf 'build.command.entry_zig %s build-obj %s -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -femit-bin=%s/obj/entry_zig.o\n' \
    "$zig" "$entryzsrc" "$out"
  printf 'build.command.staging_zig %s build-obj %s -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -femit-bin=%s/obj/staging_zig.o\n' \
    "$zig" "$stagingzsrc" "$out"
  printf 'build.command.escape_zig %s build-obj %s -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -femit-bin=%s/obj/escape_zig.o\n' \
    "$zig" "$escapezsrc" "$out"
  printf 'build.command.s1_zig %s build-obj %s -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -femit-bin=%s/obj/s1_zig.o\n' \
    "$zig" "$s1zsrc" "$out"
  printf 'build.command.utf8_zig %s build-obj %s -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -femit-bin=%s/obj/utf8_zig.o\n' \
    "$zig" "$utf8zsrc" "$out"
  printf 'build.command.helpers_zig %s build-obj %s -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -femit-bin=%s/obj/helpers_zig.o\n' \
    "$zig" "$helperszsrc" "$out"
  printf 'build.command.fallback_zig %s build-obj %s -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -femit-bin=%s/obj/fallback_zig.o\n' \
    "$zig" "$fallbackzsrc" "$out"
  printf 'build.command.tape_abi_zig_replaced %s -O2 -march=x86-64-v3 -mpclmul -std=gnu11 %s -I %s/kernel/json -DTAPE_ABI_ZIG=1 -Dleanllvm_json_tape_native=leanllvm_json_tape_native_c_adapter -c %s/kernel/json/tape_abi.c -o %s/obj/tape_abi_zig_replaced.o\n' \
    "$cc" "$(leanc --print-cflags)" "$src" "$src" "$out"
  printf 'build.command.candidate_archive cp <zig archive> %s/libnative_tape_zig_entry.a && ar d %s/libnative_tape_zig_entry.a tape_abi_zig.o entry.o tape_flat_zig.o escape.o s1_block.o utf8.o c_helpers.o tape_native.o && ar rcs %s/libnative_tape_zig_entry.a %s/obj/tape_abi_zig_replaced.o %s/obj/zig_entry.o %s/obj/entry_zig.o %s/obj/staging_zig.o %s/obj/escape_zig.o %s/obj/s1_zig.o %s/obj/utf8_zig.o %s/obj/helpers_zig.o %s/obj/fallback_zig.o\n' \
    "$out" "$out" "$out" "$out" "$out" "$out" "$out" "$out" "$out" "$out" "$out" "$out"
  printf 'baseline.exe.path %s/zigolean-releasefast-entry-check\n' "$base"
  printf 'baseline.exe.sha256 %s\n' "$(sha_of "$base/zigolean-releasefast-entry-check")"
  printf 'baseline.archive.sha256 %s\n' "$(sha_of "$base/libnative_tape_zig.a")"
  printf 'candidate.archive.path %s/libnative_tape_zig_entry.a\n' "$out"
  printf 'candidate.archive.sha256 %s\n' "$(sha_of "$out/libnative_tape_zig_entry.a")"
  printf 'candidate.archive.members %s\n' \
    "$(ar t "$out/libnative_tape_zig_entry.a" | paste -sd, -)"
  printf 'candidate.exe.path %s\n' "$entry"
  printf 'candidate.exe.sha256 %s\n' "$(sha_of "$entry")"
  for m in zig_entry entry_zig staging_zig tape_abi_zig_replaced escape_zig s1_zig utf8_zig helpers_zig fallback_zig tape_flat_zig c_helpers walk_fast; do
    printf 'candidate.object.sha256 %s.o %s\n' "$m" "$(sha_of "$out/obj/$m.o")"
  done
  printf 'candidate.object.definitions %s %s\n' "$native" "$defs"
  printf 'candidate.object.escape_list.definitions %s %s\n' "$esc_list" "$esc_in"
  printf 'candidate.object.escape_zig.definition %s %s\n' "$esc_list" "$esc_def"
  printf 'candidate.object.escape_zig.undefined %s\n' \
    "$(nm -u "$out/obj/escape_zig.o" | awk '{ print $NF }' | paste -sd, -)"
  printf 'candidate.object.fallback_zig.definition %s %s\n' "$tape_sym" "$tape_def"
  printf 'candidate.object.fallback_zig.undefined %s\n' \
    "$(nm -u "$out/obj/fallback_zig.o" | awk '{ print $NF }' | paste -sd, -)"
  printf 'candidate.object.staging_definition %s %s\n' "$staging" \
    "$(nm -g --defined-only "$out/obj/staging_zig.o" | awk -v s="$staging" '$3 == s { print $2; exit }')"
  printf 'candidate.object.staging_undefined %s\n' \
    "$(nm -u "$out/obj/staging_zig.o" | awk '{ print $NF }' | paste -sd, -)"
  for s in "${entry_syms[@]}"; do
    printf 'candidate.object.entry_zig.definition %s %s\n' "$s" \
      "$(nm -g --defined-only "$out/obj/entry_zig.o" | awk -v s="$s" '$3 == s { print $2; exit }')"
  done
  printf 'candidate.object.entry_zig.undefined %s\n' \
    "$(nm -u "$out/obj/entry_zig.o" | awk '{ print $NF }' | paste -sd, -)"
  for s in llzig_body_scan llzig_gap_recover llzig_validate_body; do
    printf 'candidate.object.helpers_zig.definition %s %s\n' "$s" \
      "$(nm -g --defined-only "$out/obj/helpers_zig.o" | awk -v s="$s" '$3 == s { print $2; exit }')"
  done
  printf 'candidate.object.helpers_zig.undefined %s\n' \
    "$(nm -u "$out/obj/helpers_zig.o" | awk '{ print $NF }' | paste -sd, -)"
  printf 'candidate.object.zig_entry.undefined %s\n' \
    "$(nm -u "$out/obj/zig_entry.o" | awk '{ print $NF }' | paste -sd, -)"
  printf 'candidate.object.zig_entry.relocations.external %s\n' \
    "$(objdump -r "$out/obj/zig_entry.o" | awk '$3 != "" && $3 !~ /^__anon_/ { print $3 }' | sort -u | paste -sd, -)"
  printf 'candidate.exe.symbol %s %s\n' "$native" "$exe_def"
  printf 'candidate.exe.undefined %s\n' \
    "$(nm -u "$entry" | awk '{ print $NF }' | sort -u | paste -sd, -)"
  printf 'candidate.exe.needed %s\n' \
    "$(readelf -d "$entry" | sed -n 's/.*Shared library: \[\(.*\)\]/\1/p' | paste -sd, -)"
  printf 'linkselection.tape_abi_zig.undefined %s\n' \
    "$(nm -u "$out/obj/tape_abi_zig_replaced.o" | awk '{print $NF}' | paste -sd, -)"
  printf 'linkselection.tape_abi_zig.relocations %s\n' \
    "$(objdump -r "$out/obj/tape_abi_zig_replaced.o" | awk '$3 ~ /leanllvm_json_tape_flat_zig|leanllvm_json_tape_flat_delivery/ { print $3 }' | sort -u | paste -sd, -)"
  printf 'linkselection.tape_flat_zig.undefined %s\n' \
    "$(nm -u "$out/obj/tape_flat_zig.o" | awk '{print $NF}' | paste -sd, -)"
  printf 'linkselection.tape_flat_zig.relocations %s\n' \
    "$(objdump -r "$out/obj/tape_flat_zig.o" | awk '$3 ~ /^leanllvm_json_tape(-0x[0-9a-f]+)?$/ { print $3 }' | sort -u | paste -sd, -)"
  printf 'reachable.members %s\n' "$(sort "$reachable" | paste -sd, -)"
  for m in $(sort "$reachable"); do
    printf 'reachable.member %s sha256=%s definitions=%s\n' "$m" \
      "$(sha_of "$prov/members/$m")" \
      "$(nm --defined-only "$prov/members/$m" | awk '$2 ~ /^[TtRrDd]$/ { print $3 }' | paste -sd, -)"
    printf 'reachable.member.undefined %s %s\n' "$m" \
      "$(nm -u "$prov/members/$m" | awk '{ print $NF }' | paste -sd, -)"
    case $m in
      s1_block.o) printf 'reachable.member.source %s kernel/json/s1_block.c\n' "$m" ;;
      entry.o) printf 'reachable.member.source %s kernel/json/entry.c\n' "$m" ;;
      entry_zig.o) printf 'reachable.member.source %s %s\n' "$m" "$entryzsrc" ;;
      escape.o) printf 'reachable.member.source %s kernel/json/escape.c\n' "$m" ;;
      escape_zig.o) printf 'reachable.member.source %s %s\n' "$m" "$escapezsrc" ;;
      utf8.o) printf 'reachable.member.source %s kernel/json/utf8.c\n' "$m" ;;
      tape_flat_zig.o) printf 'reachable.member.source %s kernel/json/tape_flat.c at -DFLAT_ENTRY_NAME=leanllvm_json_tape_flat_zig\n' "$m" ;;
      staging_zig.o) printf 'reachable.member.source %s %s\n' "$m" "$stagingzsrc" ;;
      s1_zig.o) printf 'reachable.member.source %s %s\n' "$m" "$s1zsrc" ;;
      utf8_zig.o) printf 'reachable.member.source %s %s\n' "$m" "$utf8zsrc" ;;
      helpers_zig.o) printf 'reachable.member.source %s %s\n' "$m" "$helperszsrc" ;;
      fallback_zig.o) printf 'reachable.member.source %s %s\n' "$m" "$fallbackzsrc" ;;
      c_helpers.o) printf 'reachable.member.source %s kernel/json/zig/c_helpers.c\n' "$m" ;;
      walk_fast.o) printf 'reachable.member.source %s kernel/json/zig/walk_matched.zig (walk.zig)\n' "$m" ;;
      zig_entry.o) printf 'reachable.member.source %s %s\n' "$m" "$zsrc" ;;
      *) printf 'reachable.member.source %s unknown\n' "$m" ;;
    esac
  done
  printf 'reachable.external %s\n' \
    "$(cut -f2 "$prov/closure.undefined" | sort -u | paste -sd, -)"
  printf 'unselected.by.zig_entry.closure %s\n' \
    "$(comm -23 <(ar t "$out/libnative_tape_zig_entry.a" | sort) <(sort "$reachable") | paste -sd, -)"
  printf 'link.map.path %s\n' "$map"
  printf 'link.relink.matches_candidate %s\n' "$linkmap_ok"
  if [ -f "$map" ]; then
    printf 'link.map.sha256 %s\n' "$(sha_of "$map")"
  fi
  if [ "$linkmap_ok" = yes ]; then
    printf 'link.member.extracted %s\n' \
      "$(grep -o 'libnative_tape_zig\.a([^)]*)' "$map" | sort -u | paste -sd, -)"
    awk '
         /^Archive member included to satisfy reference by file \(symbol\)/ {
           in_section = 1; member = ""; next
         }
         in_section && $0 != "" {
           if ($0 !~ /^[ \t]/) {
             if ($0 ~ /libnative_tape_zig\.a\(/) {
               member = $0
               sub(/^.*\(/, "", member); sub(/\)$/, "", member)
             } else {
               in_section = 0; member = ""
             }
             next
           }
           if (member != "") {
             line = $0
             sub(/^[ \t]+/, "", line)
             symbol = line
             sub(/^.* /, "", symbol)
             sub(/^\(/, "", symbol); sub(/\)$/, "", symbol)
             ref = line
             sub(/ \(.*$/, "", ref)
             sub(/^.*\//, "", ref)
             printf "link.selection %s <- %s (%s)\n", member, ref, symbol
             member = ""
           }
         }' "$map"
  fi
} > "$record/metadata.txt"

# --- source identity gate ----------------------------------------------------
# The manifest gate above covers only the thirteen `kernel/json` rows it lists;
# the units the ports are written from are pinned by the `source.sha256` rows of
# the differential's expected record.  Compare every ported unit's recorded row
# against that expected row and fail on a missing row or a mismatch.  The
# expected record pins `tape_abi.c` under its own key rather than as a
# `source.sha256` row; that hash is the same pin.
expected_meta=$d/expected/metadata.txt
[ -f "$expected_meta" ] || die "missing $expected_meta"
identity_paths=(kernel/json/s1_block.c kernel/json/s1_block.h
  kernel/json/s1_block_impl.h kernel/json/entry.c kernel/json/entry.h
  kernel/json/escape.c kernel/json/escape.h kernel/json/utf8.c
  kernel/json/utf8.h kernel/json/tape_native.c kernel/json/tape_native.h
  kernel/json/tape_walk.c kernel/json/tape_flat.c kernel/json/tape_flat.h
  kernel/json/tape_abi.c kernel/json/zig/walk_matched.zig
  kernel/json/zig/walk.zig kernel/json/zig/c_helpers.c)
identity_rows=0
for f in "${identity_paths[@]}"; do
  got=$(awk -v p="$f" '$1 == "source.sha256" && $2 == p { print $3; exit }' \
    "$record/metadata.txt")
  [ -n "$got" ] || die "the metadata records no source.sha256 row for $f"
  want=$(awk -v p="$f" '$1 == "source.sha256" && $2 == p { print $3; exit }' \
    "$expected_meta")
  if [ -z "$want" ]; then
    case "$f" in
      kernel/json/tape_abi.c)
        want=$(awk '$1 == "source.pin.tape_abi" { print $2; exit }' "$expected_meta") ;;
    esac
  fi
  [ -n "$want" ] || die "the expected metadata records no pinned row for $f"
  [ "$got" = "$want" ] ||
    die "source identity mismatch for $f: got $got, expected $want"
  printf 'source.identity.expected %s %s\n' "$f" "$want" \
    >> "$record/metadata.txt"
  identity_rows=$((identity_rows + 1))
done
printf 'source.identity.rows %s\n' "$identity_rows" >> "$record/metadata.txt"
printf 'source.identity.gate yes\n' >> "$record/metadata.txt"
printf 'public-build-zig-entry: source identity gate rows=%s vs %s\n' \
  "$identity_rows" "$expected_meta"

grep -qx 'link.selection zig_entry.o <- ParseNative.c.o.export (leanllvm_json_tape_native)' \
  "$record/metadata.txt" ||
  die "the link map does not record zig_entry.o satisfying leanllvm_json_tape_native"

printf 'public-build-zig-entry: candidate exe=%s archive=%s\n' \
  "$(sha_of "$entry")" "$(sha_of "$out/libnative_tape_zig_entry.a")"
printf 'public-build-zig-entry: baseline exe=%s\n' \
  "$(sha_of "$base/zigolean-releasefast-entry-check")"
printf 'public-build-zig-entry: reachable members=%s\n' "$(sort "$reachable" | paste -sd, -)"
printf 'public-build-zig-entry: metadata at %s/metadata.txt\n' "$record"
