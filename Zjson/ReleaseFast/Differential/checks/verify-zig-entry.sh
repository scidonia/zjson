#!/usr/bin/env bash
# Gate and compare the Zig-defined public entry against the preserved baseline.
#
#   bash Zjson/ReleaseFast/Differential/checks/verify-zig-entry.sh
#
# Requires the candidate build from `public-build-zig-entry.sh`.  Runs the
# public-entry differential on the candidate executable (the frozen corpus,
# the comparator and its mutating controls), runs the preserved baseline
# executable over the same corpus, requires the two observation streams to be
# byte-identical, asserts the symbol provenance of the Zig export, of the five
# Zig entry symbols, of the Zig staging symbol, of the stage-1 classifier
# masks, of the UTF-8 verdict and of the three walk helpers (the pinned
# `c_helpers.o` is gone), of the Zig escape-position list, of the Zig general
# producer (the pinned `tape_native.o` and the renamed `escape_candidate.o` are
# gone, and no member defines the expander), requires the residual non-Zig
# closure to be empty, and records an early
# end-to-end timing comparison.  The same block then times the staging's
# delegation branch on one 2 MiB document, whose max_tokens is below the
# document length; that measurement keeps its own rows and summary block.
# Walk-only timing is not part of this check:
# the walk object is the pinned one and is recorded by hash in the metadata.
#
# Writes under PUBLIC_RUN_OUT (default /tmp/releasefast-public-zig-entry-out,
# the build script's default).  The variable is exported so every child run --
# `public-run.sh`, `public-compare.sh` and the two executables -- reads and
# writes the same directory.  No environment beyond the build order is
# required.
#
# Retired/blocked in the zjson checkout: this check targets the Zig-defined
# entry tree `Zigolean/ReleaseFast/Export/` (`tape_entry.zig`,
# `tape_native.zig`, `tape_flat.zig`, `tape_escape.zig`, `tape_s1.zig`,
# `tape_utf8.zig`, `tape_helpers.zig`, `tape_fallback.zig`), which was not
# carried into this repository, together with `source-verification/pin.env`,
# `source-verification/SHA256SUMS` and the pinned 89250da kernel tree.  The
# check reports the absent historical prerequisites and exits 2; no synthetic
# sources or build outputs are created.  See `docs/RELEASE-VERIFICATION.md`.
# Exit 0 when the streams agree and the provenance holds; 2 when a historical
# prerequisite is absent; 1 otherwise.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
root=$(pwd)

d=Zjson/ReleaseFast/Differential
out=.lake/build/releasefast-public
base=$out/baseline
record=${PUBLIC_RUN_OUT:-/tmp/releasefast-public-zig-entry-out}
# `public-run.sh` has its own default; without this export it would write the
# observation stream into the public lane's directory while this check reads
# `$record/public.obs`.
export PUBLIC_RUN_OUT="$record"
entry=.lake/build/bin/zigolean-releasefast-entry-check
control=.lake/build/bin/zigolean-releasefast-entry-producer-control
base_entry=$base/zigolean-releasefast-entry-check
table=$d/public-cases.tsv
cases=$d/cases.tsv
native=leanllvm_json_tape_native
rounds=${ZIG_ENTRY_ROUNDS:-51}

die() { printf 'verify-zig-entry: %s\n' "$*" >&2; exit 1; }

blocked=()
for f in tape_native.zig tape_entry.zig tape_flat.zig tape_escape.zig \
         tape_s1.zig tape_utf8.zig tape_helpers.zig tape_fallback.zig; do
  [ -f "$root/Zjson/ReleaseFast/Export/$f" ] ||
    blocked+=("Zjson/ReleaseFast/Export/$f (historical Zigolean/ReleaseFast/Export/$f)")
done
[ -f "$root/source-verification/pin.env" ] || blocked+=("source-verification/pin.env")
[ -f "$root/source-verification/SHA256SUMS" ] || blocked+=("source-verification/SHA256SUMS")
src_default=${LEAN_LLVM_SRC:-/tmp/pinned-kernel}
if [ ! -d "$src_default/kernel/json" ] || [ ! -f "$src_default/kernel/json/zig/walk_matched.zig" ]; then
  blocked+=("pinned 89250da kernel tree at $src_default (set LEAN_LLVM_SRC to supply it)")
fi
if [ "${#blocked[@]}" -gt 0 ]; then
  printf 'verify-zig-entry: blocked: historical prerequisites absent from the zjson checkout:\n' >&2
  printf '  - %s\n' "${blocked[@]}" >&2
  printf 'verify-zig-entry: the Zig-defined entry tree is absent; no synthetic sources or outputs were created\n' >&2
  exit 2
fi

for f in "$entry" "$control" "$base_entry" "$table" "$cases" \
  "$record/metadata.txt" "$out/obj/zig_entry.o" "$out/obj/entry_zig.o" \
  "$out/obj/staging_zig.o" "$out/obj/escape_zig.o" \
  "$out/obj/s1_zig.o" "$out/obj/utf8_zig.o" "$out/obj/helpers_zig.o" \
  "$out/obj/fallback_zig.o"; do
  [ -e "$f" ] || die "missing $f; run public-build-zig-entry.sh"
done

sha_of() { sha256sum "$1" | cut -d' ' -f1; }
meta_hash() { awk -v k="$1" '$1 == k { print $2; exit }' "$record/metadata.txt"; }

# The two arms must be the binaries the metadata names, and the link map must
# show the Zig object satisfying the Lean symbol.  The observation streams
# alone cannot distinguish the two entries: both call the same producer.
[ "$(sha_of "$base_entry")" = "$(meta_hash baseline.exe.sha256)" ] ||
  die "the preserved baseline is not the one the metadata names"
[ "$(sha_of "$entry")" = "$(meta_hash candidate.exe.sha256)" ] ||
  die "the candidate executable is not the one the metadata names"
grep -qx 'link.relink.matches_candidate yes' "$record/metadata.txt" ||
  die "the link map does not reproduce the candidate executable"
grep -qx 'link.selection zig_entry.o <- ParseNative.c.o.export (leanllvm_json_tape_native)' \
  "$record/metadata.txt" ||
  die "the link map does not record zig_entry.o satisfying leanllvm_json_tape_native"

# The ported units are only identified if the build compared their recorded
# `source.sha256` rows against the pinned expected record.  Every one of the
# eighteen covered units must have been checked.
grep -qx 'source.identity.gate yes' "$record/metadata.txt" ||
  die "the build did not run the source-identity gate"
ident_rows=$(meta_hash source.identity.rows)
[ -n "$ident_rows" ] || die "the metadata records no source.identity.rows"
[ "$ident_rows" -eq 18 ] ||
  die "the source-identity gate covered '$ident_rows' rows, expected 18"
ident_expected=$(grep -c '^source.identity.expected ' "$record/metadata.txt" || true)
[ "$ident_expected" -eq "$ident_rows" ] ||
  die "the source-identity gate recorded $ident_expected expected rows for $ident_rows checked"
printf 'verify-zig-entry: source identity gate yes; rows=%s expected rows=%s\n' \
  "$ident_rows" "$ident_expected"

# --- the published differential gate on the candidate -----------------------
bash "$d/public-run.sh" > "$record/public-run.log" 2>&1 ||
  { tail -30 "$record/public-run.log" >&2; die "public-run.sh failed"; }
[ -s "$record/public.obs" ] || die "candidate produced no observation stream"
printf 'verify-zig-entry: candidate gate rows=%s sha256=%s\n' \
  "$(wc -l < "$record/public.obs")" "$(sha256sum "$record/public.obs" | cut -d' ' -f1)"

# --- the preserved baseline over the same corpus ----------------------------
PUBLIC_TABLE=$table PUBLIC_CASES=$cases "$base_entry" > "$record/baseline.obs"
PUBLIC_OBS=$record/baseline.obs bash "$d/public-compare.sh" \
  > "$record/baseline.compare.txt"
printf 'verify-zig-entry: baseline gate rows=%s sha256=%s\n' \
  "$(wc -l < "$record/baseline.obs")" "$(sha256sum "$record/baseline.obs" | cut -d' ' -f1)"

# --- byte equality -----------------------------------------------------------
if ! cmp -s "$record/baseline.obs" "$record/public.obs"; then
  cmp "$record/baseline.obs" "$record/public.obs" >&2 || true
  die "the two observation streams differ"
fi
printf 'verify-zig-entry: streams byte-identical (%s bytes)\n' \
  "$(wc -c < "$record/public.obs")"

# --- symbol provenance -------------------------------------------------------
zig_def=$(nm "$out/obj/zig_entry.o" | awk -v s="$native" '$3 == s && !done { print $2; done = 1 }')
[ "$zig_def" = T ] || die "zig_entry.o lacks a T $native"
exe_def=$(nm "$entry" | awk -v s="$native" '$3 == s && !done { print $2; done = 1 }')
[ "$exe_def" = T ] || die "candidate executable lacks a T $native"
if nm "$out/obj/tape_abi_zig_replaced.o" \
    | awk -v s="$native" '$3 == s { found = 1 } END { exit !found }'; then
  die "the renamed adapter object defines $native"
fi

# The entry unit is Zig: `entry.h`'s five symbols are defined once each, by
# entry_zig.o, and the pinned entry.o member is gone from the candidate
# archive and from its reachable set.
archive=$out/libnative_tape_zig_entry.a
[ -e "$archive" ] || die "missing $archive; run public-build-zig-entry.sh"
if ar t "$archive" | grep -qx 'entry.o'; then
  die "the candidate archive still carries entry.o"
fi
entry_syms=(leanllvm_json_entry_pos8 leanllvm_json_entry_b8 \
            leanllvm_json_entry_b3 leanllvm_json_entry_auto \
            leanllvm_json_entry_table)
entry_definers() {
  nm -g --defined-only "$archive" | awk -v s="$1" '
    /^[^ ]+\.o:$/ { m = $0; sub(/:$/, "", m); next }
    $3 == s && $2 ~ /^[Tt]$/ { print m }'
}
for s in "${entry_syms[@]}"; do
  def=$(nm "$out/obj/entry_zig.o" | awk -v s="$s" '$3 == s && !done { print $2; done = 1 }')
  [ "$def" = T ] || die "entry_zig.o lacks a T $s"
  definers=$(entry_definers "$s" | sort -u | paste -sd, -)
  [ "$definers" = "entry_zig.o" ] ||
    die "the archive defines $s in '$definers', want only entry_zig.o"
done
reach=$(grep '^reachable.member ' "$record/metadata.txt" | awk '{ print $2 }')
printf '%s\n' "$reach" | grep -qx 'entry_zig.o' ||
  die "the reachable set lacks entry_zig.o"
if printf '%s\n' "$reach" | grep -qx 'entry.o'; then
  die "the reachable set still carries entry.o"
fi
printf 'verify-zig-entry: entry symbols defined by entry_zig.o: %s\n' \
  "${entry_syms[*]}"

# The staging is Zig: `leanllvm_json_tape_flat_zig` is defined once, by
# staging_zig.o, and the pinned C staging member is gone from the candidate
# archive and from its reachable set.
staging=leanllvm_json_tape_flat_zig
if ar t "$archive" | grep -qx 'tape_flat_zig.o'; then
  die "the candidate archive still carries tape_flat_zig.o"
fi
staging_def=$(nm "$out/obj/staging_zig.o" | awk -v s="$staging" '$3 == s && !done { print $2; done = 1 }')
[ "$staging_def" = T ] || die "staging_zig.o lacks a T $staging"
staging_definers=$(entry_definers "$staging" | sort -u | paste -sd, -)
[ "$staging_definers" = "staging_zig.o" ] ||
  die "the archive defines $staging in '$staging_definers', want only staging_zig.o"
printf '%s\n' "$reach" | grep -qx 'staging_zig.o' ||
  die "the reachable set lacks staging_zig.o"
if printf '%s\n' "$reach" | grep -qx 'tape_flat_zig.o'; then
  die "the reachable set still carries tape_flat_zig.o"
fi
printf 'verify-zig-entry: staging symbol defined by staging_zig.o: %s\n' "$staging"

# The stage-1 classifier masks and the UTF-8 verdict are Zig: each symbol is
# defined once by its Zig object, both objects are in the reachable set, the
# pinned C members are gone from the archive and the reachable set, and the
# staging still calls both symbols.
s1_sym=leanllvm_json_s1_masks
utf8_sym=leanllvm_json_utf8
single_zig_member() {
  local dropped=$1 obj=$2 sym=$3 def definers
  if ar t "$archive" | grep -qx "$dropped"; then
    die "the candidate archive still carries $dropped"
  fi
  def=$(nm "$out/obj/$obj" | awk -v s="$sym" '$3 == s && !done { print $2; done = 1 }')
  [ "$def" = T ] || die "$obj lacks a T $sym"
  definers=$(entry_definers "$sym" | sort -u | paste -sd, -)
  [ "$definers" = "$obj" ] ||
    die "the archive defines $sym in '$definers', want only $obj"
  printf '%s\n' "$reach" | grep -qx "$obj" ||
    die "the reachable set lacks $obj"
  if printf '%s\n' "$reach" | grep -qx "$dropped"; then
    die "the reachable set still carries $dropped"
  fi
}
single_zig_member s1_block.o s1_zig.o "$s1_sym"
single_zig_member utf8.o utf8_zig.o "$utf8_sym"
staging_undef=$(nm -u "$out/obj/staging_zig.o" | awk '{ print $NF }')
printf '%s\n' "$staging_undef" | grep -qx "$s1_sym" ||
  die "staging_zig.o no longer references $s1_sym"
printf '%s\n' "$staging_undef" | grep -qx "$utf8_sym" ||
  die "staging_zig.o no longer references $utf8_sym"
printf 'verify-zig-entry: s1/utf8 defined by s1_zig.o/utf8_zig.o: %s %s\n' \
  "$s1_sym" "$utf8_sym"

# The three primitives the Zig walk calls are Zig: each has a `T` definition in
# helpers_zig.o, is defined by exactly one archive member (that object), the
# object is in the reachable set, the pinned c_helpers.o is gone from the
# archive and from the reachable set, and the walk still references exactly
# these three.
helper_syms=(llzig_body_scan llzig_gap_recover llzig_validate_body)
if ar t "$archive" | grep -qx 'c_helpers.o'; then
  die "the candidate archive still carries c_helpers.o"
fi
for s in "${helper_syms[@]}"; do
  def=$(nm "$out/obj/helpers_zig.o" | awk -v s="$s" '$3 == s && !done { print $2; done = 1 }')
  [ "$def" = T ] || die "helpers_zig.o lacks a T $s"
  definers=$(entry_definers "$s" | sort -u | paste -sd, -)
  [ "$definers" = "helpers_zig.o" ] ||
    die "the archive defines $s in '$definers', want only helpers_zig.o"
done
printf '%s\n' "$reach" | grep -qx 'helpers_zig.o' ||
  die "the reachable set lacks helpers_zig.o"
if printf '%s\n' "$reach" | grep -qx 'c_helpers.o'; then
  die "the reachable set still carries c_helpers.o"
fi
walk_helpers=$(nm -u "$out/obj/walk_fast.o" | awk '{ print $NF }' \
  | grep '^llzig_' | sort -u | paste -sd, - || true)
want_helpers=$(printf '%s\n' "${helper_syms[@]}" | sort -u | paste -sd, -)
[ "$walk_helpers" = "$want_helpers" ] ||
  die "walk_fast.o references '$walk_helpers', want exactly '$want_helpers'"
printf 'verify-zig-entry: walk helpers defined by helpers_zig.o: %s\n' \
  "${helper_syms[*]}"

# The general producer is Zig: `leanllvm_json_tape` is defined once, by
# fallback_zig.o, which is in the reachable set and whose definition the
# executable carries; the pinned `tape_native.o` and the renamed
# `escape_candidate.o` are gone from the archive and from the reachable set;
# and no archive member defines the expander, which the fallback object ports.
tape_sym=leanllvm_json_tape
if ar t "$archive" | grep -qx 'tape_native.o'; then
  die "the candidate archive still carries tape_native.o"
fi
if ar t "$archive" | grep -qx 'escape_candidate.o'; then
  die "the candidate archive still carries escape_candidate.o"
fi
tape_def=$(nm "$out/obj/fallback_zig.o" | awk -v s="$tape_sym" '$3 == s && !done { print $2; done = 1 }')
[ "$tape_def" = T ] || die "fallback_zig.o lacks a T $tape_sym"
tape_definers=$(entry_definers "$tape_sym" | sort -u | paste -sd, -)
[ "$tape_definers" = "fallback_zig.o" ] ||
  die "the archive defines $tape_sym in '$tape_definers', want only fallback_zig.o"
printf '%s\n' "$reach" | grep -qx 'fallback_zig.o' ||
  die "the reachable set lacks fallback_zig.o"
if printf '%s\n' "$reach" | grep -qx 'tape_native.o'; then
  die "the reachable set still carries tape_native.o"
fi
if printf '%s\n' "$reach" | grep -qx 'escape_candidate.o'; then
  die "the reachable set still carries escape_candidate.o"
fi
exe_tape=$(nm "$entry" | awk -v s="$tape_sym" '$3 == s && !done { print $2; done = 1 }')
[ "$exe_tape" = T ] || die "the candidate executable lacks a T $tape_sym"
printf '%s\n' "$staging_undef" | grep -qx "$tape_sym" ||
  die "staging_zig.o no longer references $tape_sym"
printf 'verify-zig-entry: general producer defined by fallback_zig.o and called by staging_zig.o: %s\n' \
  "$tape_sym"

# The escape-position list is Zig: `leanllvm_json_escape_list` is defined once,
# by escape_zig.o, and the pinned `escape.o` is gone.  The expander the
# fallback's walk reaches is ported inside `fallback_zig.o`; no expander object
# exists.
esc_list=leanllvm_json_escape_list
esc_expand=leanllvm_json_escape_expand
if ar t "$archive" | grep -qx 'escape.o'; then
  die "the candidate archive still carries escape.o"
fi
esc_def=$(nm "$out/obj/escape_zig.o" | awk -v s="$esc_list" '$3 == s && !done { print $2; done = 1 }')
[ "$esc_def" = T ] || die "escape_zig.o lacks a T $esc_list"
esc_definers=$(entry_definers "$esc_list" | sort -u | paste -sd, -)
[ "$esc_definers" = "escape_zig.o" ] ||
  die "the archive defines $esc_list in '$esc_definers', want only escape_zig.o"
exp_definers=$(entry_definers "$esc_expand" | sort -u | paste -sd, -)
[ -z "$exp_definers" ] ||
  die "the archive defines $esc_expand in '$exp_definers', want no definer"
printf '%s\n' "$reach" | grep -qx 'escape_zig.o' ||
  die "the reachable set lacks escape_zig.o"
if printf '%s\n' "$reach" | grep -qx 'escape.o'; then
  die "the reachable set still carries escape.o"
fi
printf 'verify-zig-entry: escape list defined by escape_zig.o; no expander definer: %s\n' \
  "$esc_list"

members=$(grep -c '^reachable.member ' "$record/metadata.txt" || true)
[ "$members" -gt 0 ] || die "metadata records no reachable archive member"
c_members=$(grep '^reachable.member ' "$record/metadata.txt" \
  | awk '{ print $2 }' | sort | paste -sd, -)
printf 'verify-zig-entry: %s reachable objects: %s\n' "$members" "$c_members"

# --- residual non-Zig closure ------------------------------------------------
# Every reachable member has a source row, and every source row beginning
# `Zigolean/ReleaseFast/Export/` is a Zig unit; the pinned Zig walk is Zig by
# its `.zig` name.  Any other row is C, and the closure must hold none: the
# fallback is Zig, so no C member is reachable from `zig_entry.o`.  The list is
# derived from the record's own `reachable.member.source` rows, never from a
# hardcoded set, so a C unit creeping back into the closure fails here.
src_rows=$(grep -c '^reachable.member.source ' "$record/metadata.txt" || true)
[ "$src_rows" -eq "$members" ] ||
  die "the metadata records $src_rows source rows for $members reachable members"
residual=$(awk '
  $1 == "reachable.member.source" {
    if ($3 ~ /^Zigolean\/ReleaseFast\/Export\//) next
    if ($3 ~ /\.zig$/) next
    print $2
  }' "$record/metadata.txt" | sort | paste -sd, -)
printf 'verify-zig-entry: residual non-Zig reachable members: %s\n' "$residual"
[ -z "$residual" ] ||
  die "the residual non-Zig closure is '$residual', want empty"

# A call site in the executable, beside the definition.
calls=$(objdump -d "$entry" | grep -c "call.*<$native" || true)
printf 'verify-zig-entry: call sites to %s in the executable: %s\n' "$native" "$calls"

# --- early timing ------------------------------------------------------------
# One run is the whole frozen corpus through the public entry.  The arms are
# interleaved so drift cannot favour one; the first pair is reported as warm-up
# and excluded from the median.  This is an early measurement of named
# executables, not the frozen V2 gate, which pins its own executable hashes.
timing=$record/timing.tsv
printf 'arm\trun\tnanoseconds\n' > "$timing"
arm_run() {
  local arm=$1 bin=$2 run=$3 start end ns
  start=$(date +%s%N)
  PUBLIC_TABLE=$table PUBLIC_CASES=$cases "$bin" > /dev/null
  end=$(date +%s%N)
  ns=$(( end - start ))
  printf '%s\t%s\t%s\n' "$arm" "$run" "$ns" >> "$timing"
}
for i in $(seq 1 "$rounds"); do
  arm_run candidate "$entry" "$i"
  arm_run baseline "$base_entry" "$i"
done

median() {
  awk -F'\t' -v arm="$1" '$1 == arm && $2 + 0 >= 2 { print $3 }' "$timing" \
    | sort -n | awk '{ v[NR] = $1 } END { if (NR) print v[int((NR + 1) / 2)] }'
}
warm_c=$(awk -F'\t' '$1 == "candidate" && $2 == 1 { print $3 }' "$timing")
warm_b=$(awk -F'\t' '$1 == "baseline" && $2 == 1 { print $3 }' "$timing")
# The headline median excludes the warm-up pair, which is reported separately.
med_c=$(median candidate)
med_b=$(median baseline)
[ -n "$med_c" ] && [ -n "$med_b" ] && [ "$med_b" -gt 0 ] ||
  die "timing rows are missing"
ppm=$(awk -v c="$med_c" -v b="$med_b" 'BEGIN { printf "%d", (c / b) * 1000000 + 0.5 }')
{
  printf 'rounds %s\n' "$rounds"
  printf 'candidate.median.ns %s\n' "$med_c"
  printf 'baseline.median.ns %s\n' "$med_b"
  printf 'candidate/baseline.ppm %s\n' "$ppm"
  printf 'warmup.candidate.ns %s\n' "$warm_c"
  printf 'warmup.baseline.ns %s\n' "$warm_b"
  printf 'reference.threshold ppm<=1100000 (the frozen V2 end-to-end threshold; not enforced on this early measurement)\n'
  printf 'walk-only not measured: walk_fast.o is the pinned walk object, sha256 below\n'
  printf 'walk_fast.o.sha256 %s\n' "$(sha_of "$out/obj/walk_fast.o")"
} > "$record/timing-summary.txt"

# --- delegation-branch timing ------------------------------------------------
# The corpus timing above sets max_tokens = n on its ordinary rows except the
# zero-length row (1); its two `fallback-*` rows delegate only over 2- and
# 8-byte documents (max_tokens 1 and 7), so no corpus row times a large
# delegation.  This document is 2 MiB inside one JSON string with
# max_tokens below its length, so `tapeFlatZig`'s `cap < n or max_tokens < n`
# test hands the whole document to the committed producer: `fallback_zig.o` in
# the candidate, the pinned C object in the baseline.  The arms are interleaved
# and the first pair is excluded from the median, as above.  The document is
# deterministic; an existing copy is reused once its length and sha256 are
# checked.
large_dir=$record/large
large_bytes=2097154
large_sha=0520d05e3bdb78cd91e1b775d24460c29115c2284ab193091825c1c093d7191e
large_tokens=1048576
large_depth=520
[ "$large_tokens" -lt "$large_bytes" ] ||
  die "the delegation fixture does not force delegation (max_tokens $large_tokens, n $large_bytes)"
mkdir -p "$large_dir"
large_doc=$(cd "$large_dir" && pwd)/document.json
if [ ! -f "$large_doc" ] || [ "$(wc -c < "$large_doc")" -ne "$large_bytes" ] ||
   [ "$(sha_of "$large_doc")" != "$large_sha" ]; then
  {
    printf '"'
    dd if=/dev/zero bs=1048576 count=2 status=none | tr '\0' a
    printf '"'
  } > "$large_doc"
fi
[ "$(wc -c < "$large_doc")" -eq "$large_bytes" ] ||
  die "the delegation document is $(wc -c < "$large_doc") bytes, want $large_bytes"
[ "$(sha_of "$large_doc")" = "$large_sha" ] ||
  die "the delegation document sha256 is $(sha_of "$large_doc"), want $large_sha"

large_cases=$large_dir/cases.tsv
large_table=$large_dir/public-cases.tsv
{
  printf 'name\tpath\tclass\tdepth\tbytes\tsha256\n'
  printf 'large\t%s\taccept\t%s\t%s\t%s\n' \
    "$large_doc" "$large_depth" "$large_bytes" "$large_sha"
} > "$large_cases"
{
  printf '# Delegation-branch differential: name, source case, coverage tag, expected public outcome, limits.\n'
  printf '# max_tokens is below the document length, so the staging delegates to the committed producer.\n'
  printf 'name\tsource_case\tcoverage\toutcome\tmax_input\tmax_depth\tmax_tokens\n'
  printf 'large\tlarge\tplain\tok\t%s\t%s\t%s\n' \
    "$large_bytes" "$large_depth" "$large_tokens"
} > "$large_table"

delegation_timing=$record/delegation-timing.tsv
printf 'arm\trun\tnanoseconds\n' > "$delegation_timing"
large_run() {
  local arm=$1 bin=$2 run=$3 start end ns
  start=$(date +%s%N)
  PUBLIC_TABLE=$large_table PUBLIC_CASES=$large_cases "$bin" > /dev/null ||
    die "$arm failed on the delegation document"
  end=$(date +%s%N)
  ns=$(( end - start ))
  printf '%s\t%s\t%s\n' "$arm" "$run" "$ns" >> "$delegation_timing"
}
for i in $(seq 1 "$rounds"); do
  large_run candidate "$entry" "$i"
  large_run baseline "$base_entry" "$i"
done

delegation_median() {
  awk -F'\t' -v arm="$1" '$1 == arm && $2 + 0 >= 2 { print $3 }' "$delegation_timing" \
    | sort -n | awk '{ v[NR] = $1 } END { if (NR) print v[int((NR + 1) / 2)] }'
}
d_warm_c=$(awk -F'\t' '$1 == "candidate" && $2 == 1 { print $3 }' "$delegation_timing")
d_warm_b=$(awk -F'\t' '$1 == "baseline" && $2 == 1 { print $3 }' "$delegation_timing")
d_med_c=$(delegation_median candidate)
d_med_b=$(delegation_median baseline)
[ -n "$d_med_c" ] && [ -n "$d_med_b" ] && [ "$d_med_b" -gt 0 ] ||
  die "delegation timing rows are missing"
d_ppm=$(awk -v c="$d_med_c" -v b="$d_med_b" 'BEGIN { printf "%d", (c / b) * 1000000 + 0.5 }')
{
  printf '\n'
  printf 'delegation.document.path %s\n' "$large_doc"
  printf 'delegation.document.bytes %s\n' "$large_bytes"
  printf 'delegation.document.sha256 %s\n' "$large_sha"
  printf 'delegation.max_tokens %s\n' "$large_tokens"
  printf 'delegation.rounds %s\n' "$rounds"
  printf 'delegation.candidate.median.ns %s\n' "$d_med_c"
  printf 'delegation.baseline.median.ns %s\n' "$d_med_b"
  printf 'delegation.candidate/baseline.ppm %s\n' "$d_ppm"
  printf 'delegation.warmup.candidate.ns %s\n' "$d_warm_c"
  printf 'delegation.warmup.baseline.ns %s\n' "$d_warm_b"
  printf 'delegation.scope the staging delegation branch (max_tokens < n): candidate fallback_zig.o Zig producer against the baseline pinned C producer; not the frozen V2 gate\n'
} >> "$record/timing-summary.txt"
cat "$record/timing-summary.txt"

printf 'verify-zig-entry: streams agree; provenance holds; record at %s\n' "$record"
