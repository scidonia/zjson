#!/usr/bin/env bash
# Reproduce and gate the ReleaseFast public-entry differential.
#
#   bash Zjson/ReleaseFast/Differential/checks/verify-public.sh
#
# Rebuilds the archive and both executables, re-runs the differential, the
# synthetic producer control and the comparator, requires the tracked record
# byte for byte, requires the archive's member set and the link selection, and
# runs every mutating control (each must fail for its named field while the
# no-op control passes).  The final step inspects the Delivery module's axiom
# census.
#
# Historical prerequisites are absent in the zjson checkout:
# `source-verification/pin.env`, `source-verification/SHA256SUMS`,
# `Zjson/ReleaseFast/Differential/controls/fake_producer.c`, and the pinned
# 89250da kernel tree (`public-build.sh` defaults to `/tmp/pinned-kernel`).
# The tracked `expected-public/` record retains `source.sha256` rows naming the
# removed `Zigolean/ReleaseFast/Differential/...` tree.  The check reports these
# exact blockers and exits 2 instead of building or fabricating them; see
# `docs/RELEASE-VERIFICATION.md`.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
root=$(pwd)

d=Zjson/ReleaseFast/Differential
exp=$d/expected-public
out=${PUBLIC_RUN_OUT:-/tmp/releasefast-public-out}
entry=.lake/build/bin/zigolean-releasefast-entry-check
control=.lake/build/bin/zigolean-releasefast-entry-producer-control

pin_env=$root/source-verification/pin.env
manifest=$root/source-verification/SHA256SUMS
die() { printf 'verify-public: %s\n' "$*" >&2; exit 1; }

blocked=()
[ -f "$pin_env" ] || blocked+=("source-verification/pin.env")
[ -f "$manifest" ] || blocked+=("source-verification/SHA256SUMS")
[ -f "$d/controls/fake_producer.c" ] || blocked+=("Zjson/ReleaseFast/Differential/controls/fake_producer.c")
src_default=${LEAN_LLVM_SRC:-/tmp/pinned-kernel}
if [ ! -d "$src_default/kernel/json" ] || [ ! -f "$src_default/kernel/json/zig/walk_matched.zig" ]; then
  blocked+=("pinned 89250da kernel tree at $src_default (public-build.sh default /tmp/pinned-kernel; set LEAN_LLVM_SRC to supply it)")
fi
if [ "${#blocked[@]}" -gt 0 ]; then
  printf 'verify-public: blocked: historical public-entry differential prerequisites absent from the zjson checkout:\n' >&2
  printf '  - %s\n' "${blocked[@]}" >&2
  printf 'verify-public: recorded expected-public/ metadata is retained; no historical artifact was fabricated\n' >&2
  exit 2
fi

# shellcheck source=../../../../source-verification/pin.env
. "$pin_env"
zig=${ZIG:-${ZIG_DEFAULT:-/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig}}

[ -f "$exp/public.obs" ] || die "missing $exp/public.obs"
[ -f "$exp/metadata.txt" ] || die "missing $exp/metadata.txt"
[ -f "$exp/controls.txt" ] || die "missing $exp/controls.txt"
[ -f "$exp/coverage.txt" ] || die "missing $exp/coverage.txt"
[ -f "$exp/observations.sha256" ] || die "missing $exp/observations.sha256"
[ -x "$zig" ] || die "pinned Zig not found at $zig"

# --- reproduce ---------------------------------------------------------------
bash "$d/public-build.sh"
bash "$d/public-run.sh"

# --- tools -------------------------------------------------------------------
lean_version=$(lean --version | head -n1)
case $lean_version in *4.35.0*) ;; *) die "lean version is $lean_version, want 4.35.0" ;; esac
zig_version=$("$zig" version)
[ "$zig_version" = "$ZIG_VERSION" ] || die "zig version is $zig_version, want $ZIG_VERSION"
printf 'lean: path=%s version=%s\n' "$(command -v lean)" "$lean_version"
printf 'zig: path=%s version=%s\n' "$zig" "$zig_version"

# --- recorded bytes ----------------------------------------------------------
echo '== recorded observations =='
( cd "$exp" && sha256sum -c observations.sha256 )
for f in public.obs metadata.txt controls.txt coverage.txt observations.sha256; do
  diff -u "$exp/$f" "$out/$f" || die "regenerated $f differs from expected-public/$f"
done
printf 'verify-public: tracked record reproduced byte for byte\n'

# --- executable identity -----------------------------------------------------
meta_exe=$(grep '^exe.entry.sha256 ' "$out/metadata.txt" | cut -d' ' -f2)
[ -n "$meta_exe" ] || die "metadata records no executable hash"
[ "$(sha256sum "$entry" | cut -d' ' -f1)" = "$meta_exe" ] ||
  die "executable hash differs from the recorded one"
meta_ctl=$(grep '^exe.control.sha256 ' "$out/metadata.txt" | cut -d' ' -f2)
[ "$(sha256sum "$control" | cut -d' ' -f1)" = "$meta_ctl" ] ||
  die "producer-control hash differs from the recorded one"
printf 'executable: sha256=%s\n' "$meta_exe"
printf 'producer-control: sha256=%s\n' "$meta_ctl"

# --- archive composition and link selection ----------------------------------
archive=.lake/build/releasefast-public/libnative_tape_zig.a
baseline=.lake/build/releasefast-public/libnative_tape_baseline.a
[ -f "$archive" ] || die "missing $archive"
[ -f "$baseline" ] || die "missing $baseline"

want_baseline='s1_block.o,entry.o,escape.o,utf8.o,tape_native.o,tape_flat.o,tape_flat_delivery.o,tape_flat_walk_nopol.o,tape_flat_walk_pol.o,tape_flat_walk_empty.o,tape_flat_walk_delivery_nopol.o,tape_flat_walk_delivery_pol.o,tape_abi.o'
want_zig='s1_block.o,entry.o,escape.o,utf8.o,tape_native.o,tape_flat.o,tape_flat_delivery.o,tape_flat_walk_nopol.o,tape_flat_walk_pol.o,tape_flat_walk_empty.o,tape_flat_walk_delivery_nopol.o,tape_flat_walk_delivery_pol.o,tape_abi_zig.o,tape_flat_zig.o,c_helpers.o,walk_fast.o'
got_baseline=$(ar t "$baseline" | paste -sd, -)
got_zig=$(ar t "$archive" | paste -sd, -)
[ "$got_baseline" = "$want_baseline" ] || die "baseline archive members: $got_baseline"
[ "$got_zig" = "$want_zig" ] || die "Zig archive members: $got_zig"
printf 'archive: baseline=13 members zig=16 members\n'

if ar t "$archive" | grep -qx 'tape_abi.o'; then
  die "Zig archive still carries tape_abi.o"
fi
ar t "$archive" | grep -qx 'tape_abi_zig.o' || die "Zig archive lacks tape_abi_zig.o"

obj=.lake/build/releasefast-public/obj
nm -u "$obj/tape_abi_zig.o" | awk '{print $NF}' | grep -qx 'leanllvm_json_tape_flat_zig' ||
  die "tape_abi_zig.o does not reference leanllvm_json_tape_flat_zig"
objdump -r "$obj/tape_abi_zig.o" | grep -q 'leanllvm_json_tape_flat_zig' ||
  die "tape_abi_zig.o has no relocation to leanllvm_json_tape_flat_zig"
nm -u "$obj/tape_flat_zig.o" | awk '{print $NF}' | grep -qx 'leanllvm_json_tape' ||
  die "tape_flat_zig.o does not reference the committed producer"
objdump -r "$obj/tape_flat_zig.o" | grep -Eq 'leanllvm_json_tape(-0x[0-9a-f]+)?$' ||
  die "tape_flat_zig.o has no relocation to leanllvm_json_tape"
printf 'link selection: adapter relocates to the Zig producer; capacity fallback is linked\n'

for sym in leanllvm_json_tape_flat_zig leanllvm_json_zig_walk_val_nopol \
    leanllvm_json_zig_walk_val_pol leanllvm_json_zig_walk_empty \
    leanllvm_json_tape llzig_gap_recover llzig_body_scan llzig_validate_body; do
  nm "$entry" | awk -v s="$sym" '$3 == s && $2 ~ /^[TtWw]$/ { found=1 } END { exit !found }' ||
    die "executable does not define $sym"
done
for sym in llzig_string_body llzig_source_offset; do
  nm .lake/build/releasefast-public/obj/c_helpers.o |
    awk -v s="$sym" '$3 == s { found=1 } END { exit !found }' ||
    die "the helper object does not define $sym"
done
if nm "$entry" | awk '$3 == "llzig_string_body" { found=1 } END { exit !found }'; then
  printf 'executable: llzig_string_body survives --gc-sections\n'
else
  printf 'executable: llzig_string_body is defined in c_helpers.o but not extracted (unreferenced by the Zig walk)\n'
fi
printf 'executable: producer, three walk exports, referenced helpers and fallback defined\n'

# --- controls ----------------------------------------------------------------
check_control() {
  local flag=$1 case_name=$2 field=$3 output rc
  set +e
  output=$(PUBLIC_RUN_OUT=$out bash "$d/public-compare.sh" "$flag" "$case_name" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || die "control $flag exited $rc, want 1: $output"
  [ "$output" = "mismatch case=$case_name field=$field" ] ||
    die "control $flag printed '$output'"
  printf '%s: exit 1 field=%s\n' "$flag" "$field"
}

set +e
PUBLIC_RUN_OUT=$out bash "$d/public-compare.sh" --control-none > "$out/control-none.txt" 2>&1
none_rc=$?
set -e
[ "$none_rc" -eq 0 ] || die "control-none exited $none_rc"
printf 'control-none: ok\n'

check_control --control-word empty-object nat.words
check_control --control-count empty-object nat.count
check_control --control-tokens empty-object nat.tokens
check_control --control-status empty-object nat.status
check_control --control-error empty-object nat.error
check_control --control-limits empty-object limits
check_control --control-coverage empty-object coverage
check_control --control-outcome empty-object outcome
check_control --control-name empty-object name
check_control --control-class empty-object class

# --- the delivery axiom census ----------------------------------------------
echo '== delivery axiom census =='
lake env lean Zjson/ReleaseFast/Public/Delivery.lean > "$out/axioms.txt" 2>&1 ||
  { cat "$out/axioms.txt" >&2; die "Delivery.lean did not elaborate"; }
if grep -q 'sorryAx' "$out/axioms.txt"; then
  cat "$out/axioms.txt" >&2
  die "the delivery record depends on sorryAx"
fi
grep -Eq 'depends on axioms|does not depend on any axioms' "$out/axioms.txt" ||
  die "the axiom census produced no lines"
bad=$(grep -o '\[[^]]*\]' "$out/axioms.txt" |
  tr -d '[]' | tr ',' '\n' | sed 's/^ *//; s/ *$//' |
  grep -Ev '^(propext|Classical\.choice|Quot\.sound|)$' | sort -u || true)
[ -z "$bad" ] || die "unexpected axiom(s): $bad"
printf 'axioms: propext, Classical.choice, Quot.sound only; no sorryAx\n'

printf 'verify-public: OK observations=%s metadata=%s\n' \
  "$(sha256sum "$exp/public.obs" | cut -d' ' -f1)" \
  "$(sha256sum "$exp/metadata.txt" | cut -d' ' -f1)"
