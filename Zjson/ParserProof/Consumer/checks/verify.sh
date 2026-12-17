#!/usr/bin/env bash
# Reproduce and gate the kernel consumer differential.
#
#   bash Zigolean/ParserProof/Consumer/checks/verify.sh
#
# Re-observes the pin and tool versions, checks every kernel/json manifest row,
# runs the differential, gates the native link's undefined symbols, requires the
# allowed axiom set, checks the recorded observation and metadata bytes, and
# requires the five mutations to fail for their named field while the no-op
# control passes.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
root=$(pwd)

consumer=Zigolean/ParserProof/Consumer
exp=$consumer/expected
out=${CONSUMER_OUT:-/tmp/h4-consumer-out}
manifest=source-verification/SHA256SUMS

lean_prefix=${LEAN_PREFIX:-/nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4.35.0/bin}
cc_prefix=${CC_PREFIX:-/nix/store/1pin5ppvqb4k98yms7xw7xpwb88gilwh-gcc-wrapper-15.3.0/bin}
[ -d "$lean_prefix" ] && PATH=$lean_prefix:$PATH
[ -d "$cc_prefix" ] && PATH=$cc_prefix:$PATH
export PATH

cc=${CC:-cc}
command -v "$cc" >/dev/null 2>&1 || { printf 'verify: C compiler %s not found\n' "$cc" >&2; exit 1; }
command -v lean >/dev/null 2>&1 || { printf 'verify: lean not found\n' >&2; exit 1; }
command -v lake >/dev/null 2>&1 || { printf 'verify: lake not found\n' >&2; exit 1; }

die() { printf 'verify: %s\n' "$*" >&2; exit 1; }

[ -f "$exp/metadata.txt" ] || die "missing $exp/metadata.txt"
[ -f "$exp/observations.sha256" ] || die "missing $exp/observations.sha256"
[ -f "$exp/reasons.tsv" ] || die "missing $exp/reasons.tsv"
[ -f "$consumer/checks/axioms.lean" ] || die "missing checks/axioms.lean"

# --- pin ---------------------------------------------------------------------
# shellcheck source=../../../../source-verification/pin.env
. source-verification/pin.env
src=${LEAN_LLVM_SRC:-$LEAN_LLVM_SRC_DEFAULT}
[ -d "$src/kernel/json" ] || die "pinned kernel source not found at $src"
pin_rows=$(awk '$2 ~ /^kernel\/json\//' "$manifest" | wc -l)
( cd "$src" && awk '$2 ~ /^kernel\/json\//' "$root/$manifest" | sha256sum -c --strict - ) \
  > "$out/pin-check.txt" 2>&1 || { cat "$out/pin-check.txt" >&2; die "pin hash mismatch"; }
printf 'pin: commit=%s root=%s manifest_sha256=%s kernel_rows=%s verified\n' \
  "$LEAN_LLVM_COMMIT" "$src" "$(sha256sum "$manifest" | cut -d' ' -f1)" "$pin_rows"

# --- tools -------------------------------------------------------------------
lean_version=$(lean --version | head -n1)
case $lean_version in *4.35.0*) ;; *) die "lean version is $lean_version, want 4.35.0" ;; esac
cc_version=$("$cc" --version | head -n1)
case $cc_version in *15.3.0*) ;; *) die "C compiler version is $cc_version, want 15.3.0" ;; esac
if command -v zig >/dev/null 2>&1; then
  printf 'zig: present %s\n' "$(command -v zig)"
else
  printf 'zig: absent\n'
fi
printf 'lean: path=%s version=%s\n' "$(command -v lean)" "$lean_version"
printf 'cc: path=%s version=%s\n' "$(command -v "$cc")" "$cc_version"

# --- run ---------------------------------------------------------------------
CC="$cc" bash "$consumer/run.sh"
printf 'build: target=Zigolean.ParserProof.Consumer.ModelRunner ok\n'

# --- body-oracle application check -------------------------------------------
# The module applies the producer at the tracked `object` corpus row; it must
# build and admit exactly that row's model verdict.
if ! lake build Zigolean.ParserProof.Consumer.BodyOracleCheck \
      > "$out/body-oracle-build.txt" 2>&1; then
  cat "$out/body-oracle-build.txt" >&2
  die "body-oracle module build failed"
fi
body_oracle_line='body-oracle object produced model-verdict=none'
body_oracle_out=$(lake env lean --run "$consumer/BodyOracleCheck.lean" 2>&1) ||
  { printf '%s\n' "$body_oracle_out" >&2; die "body-oracle checker failed"; }
printf '%s\n' "$body_oracle_out"
[ "$body_oracle_out" = "$body_oracle_line" ] ||
  die "body-oracle checker printed unexpected output: $body_oracle_out"
printf 'body-oracle: object corpus admission ok\n'

# --- native symbol gate ------------------------------------------------------
nm -u "$out/kernel-driver" > "$out/nm-undefined.txt"
cat "$out/nm-undefined.txt"
if grep -q 'leanllvm_\|stage2_\|json_walk' "$out/nm-undefined.txt"; then
  die "native link leaves an unresolved producer symbol"
fi
bad_syms=$(awk '{print $NF}' "$out/nm-undefined.txt" |
  grep -Ev '@GLIBC_|^(_ITM_deregisterTMCloneTable|_ITM_registerTMCloneTable|__gmon_start__|__cxa_finalize)$' || true)
[ -z "$bad_syms" ] || die "unexpected undefined symbol(s): $bad_syms"
printf 'nm: undefined symbols are libc/libm only\n'

# --- axiom / sorry gate ------------------------------------------------------
lake env lean "$consumer/checks/axioms.lean" > "$out/axioms.txt" 2>&1 ||
  { cat "$out/axioms.txt" >&2; die "axioms.lean failed"; }
cat "$out/axioms.txt"
if grep -q 'sorryAx' "$out/axioms.txt"; then die "axiom report contains sorryAx"; fi
awk '/depends on axioms:/ { line=$0; while (line !~ /\]$/ && getline) line=line " " $0; gsub(/[[:space:]]+/, " ", line); sub(/ $/, "", line); print line }' \
  "$out/axioms.txt" > "$out/axioms-normalized.txt"
grep -q 'depends on axioms:' "$out/axioms-normalized.txt" ||
  die "axiom report has no depends-on-axioms line"
bad_ax=$(grep -Ev '\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$' \
  "$out/axioms-normalized.txt" || true)
[ -z "$bad_ax" ] || die "disallowed axiom set: $bad_ax"
printf 'axioms: allowed set only, no sorryAx\n'

# --- recorded bytes ----------------------------------------------------------
echo '== recorded observations =='
( cd "$out" && sha256sum -c "$root/$exp/observations.sha256" )
echo '== recorded metadata =='
diff -u "$exp/metadata.txt" "$out/metadata.txt" || die "regenerated metadata differs from expected/metadata.txt"
echo '== compiled inputs =='
grep '^source.sha256 ' "$out/metadata.txt"

# --- compare and controls ----------------------------------------------------
echo '== compare =='
bash "$consumer/compare.sh"

check_control() {
  local flag=$1 case_name=$2 field=$3 output rc
  set +e
  output=$(bash "$consumer/compare.sh" "$flag" "$case_name" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || die "control $flag exited $rc, want 1: $output"
  printf '%s\n' "$output" | grep -qx "mismatch case=$case_name field=$field" ||
    die "control $flag did not report case=$case_name field=$field: $output"
  printf '%s: exit 1 field=%s\n' "$flag" "$field"
}

set +e
none_out=$(bash "$consumer/compare.sh" --control-none 2>&1)
none_rc=$?
set -e
[ "$none_rc" -eq 0 ] || die "control-none exited $none_rc: $none_out"
printf '%s\n' "$none_out" | grep -q '^compare: 17 rows agree, ' ||
  die "control-none did not report the expected agreement: $none_out"

check_control --control-word object words
check_control --control-count object count
check_control --control-offset refuse-trailing offset
check_control --control-reason refuse-trailing reason
check_control --control-status object status

printf 'controls: 5/5 failed as required; control-none: ok\n'
printf 'verify: OK native.obs=%s model.obs=%s\n' \
  "$(sha256sum "$out/native.obs" | cut -d' ' -f1)" \
  "$(sha256sum "$out/model.obs" | cut -d' ' -f1)"
