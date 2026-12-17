#!/usr/bin/env bash
# The public entry's decode fallback reports the producer header it is given,
# the release executable links the Zig producer and the committed capacity
# fallback, and the fallback rows behave as the record says.
#
#   bash Zigolean/ReleaseFast/Differential/contracts/public-fallback.sh
#
# The control executable is a build output.  When it is present it is re-run
# on the recorded document and its output must be byte-identical to the
# recorded line; when it is absent (a checkout that only carries the tracked
# record) the recorded line and the release rows are checked instead.  The
# scenario never builds anything and never links the fake producer into the
# release stream.
set -euo pipefail
export LC_ALL=C

cd "$(dirname "$0")/../../../.."
d=Zigolean/ReleaseFast/Differential
exp=$d/expected-public
meta=$exp/metadata.txt
obs=$exp/public.obs
ctl_file=$exp/controls.txt
tmp=$(mktemp -d "${TMPDIR:-/tmp}/public-fallback.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fail() { printf 'public-fallback: %s\n' "$*" >&2; exit 1; }

[ -f "$ctl_file" ] || fail "missing expected-public/controls.txt"

field_of() { # tab-separated observation line, field key
  printf '%s' "$1" | tr '\t' '\n' | awk -F= -v k="$2" '$1 == k { print $2; exit }'
}

obs_line() { # case name
  awk -F'\t' -v n="$1" '$1 == "case" && $2 == n { print; exit }' "$obs"
}

expect_field() { # line name key want
  local got
  got=$(field_of "$1" "$3")
  [ "$got" = "$4" ] || fail "$2 $3 is '$got', want '$4'"
}

# --- the recorded control ----------------------------------------------------
want_control=$'control\tproducer-refusal\tsource=empty-object\tlimits=1048576,128,1048576\tref=ok\tstatus=invalid\terror=invalid:badLiteral:0:66616c7365\texpected=invalid:badLiteral:0:66616c7365\tclass=pass'
recorded=$(grep -m1 '^control' "$ctl_file")
[ -n "$recorded" ] || fail "controls.txt has no control line"
recorded=${recorded#control$'\t'}
[ "$recorded" = "$want_control" ] ||
  fail "controls.txt control line is '$recorded', want the producer-refusal line"

# --- the release-side empty-object facts ------------------------------------
release=$(grep -m1 '^release-side' "$ctl_file")
[ -n "$release" ] || fail "controls.txt has no release-side line"
release=${release#release-side$'\t'}
empty=$(obs_line empty-object)
[ -n "$empty" ] || fail "public.obs has no empty-object row"
[ "$release" = "$empty" ] ||
  fail "controls.txt release-side empty-object line differs from public.obs"
expect_field "$release" empty-object ref.status ok
expect_field "$release" empty-object nat.status ok
expect_field "$release" empty-object nat.count 2
expect_field "$release" empty-object class agree

# --- the recorded link selection --------------------------------------------
[ -f "$meta" ] || fail "missing expected-public/metadata.txt"

meta_value() { # key
  awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$meta"
}
has_token() { printf '%s' "$1" | tr ',' '\n' | grep -qxF -- "$2"; }
has_reloc() { printf '%s' "$1" | tr ',' '\n' | grep -qF -- "$2-"; }

for key in linkselection.tape_abi_zig.relocations linkselection.tape_flat_zig.relocations \
    linkselection.tape_abi_zig.undefined linkselection.tape_flat_zig.undefined; do
  m=$(grep "^$key " "$meta" || true)
  c=$(grep "^$key " "$ctl_file" || true)
  [ -n "$m" ] || fail "metadata records no $key"
  [ "$c" = "$m" ] || fail "controls.txt $key line differs from metadata"
done

abi_undef=$(meta_value linkselection.tape_abi_zig.undefined)
abi_reloc=$(meta_value linkselection.tape_abi_zig.relocations)
flat_undef=$(meta_value linkselection.tape_flat_zig.undefined)
flat_reloc=$(meta_value linkselection.tape_flat_zig.relocations)

has_token "$abi_undef" leanllvm_json_tape_flat_zig ||
  fail "tape_abi_zig.o does not reference leanllvm_json_tape_flat_zig"
has_reloc "$abi_reloc" leanllvm_json_tape_flat_zig ||
  fail "tape_abi_zig.o has no relocation to leanllvm_json_tape_flat_zig"
has_token "$flat_undef" leanllvm_json_tape ||
  fail "tape_flat_zig.o does not reference the committed producer leanllvm_json_tape"
has_reloc "$flat_reloc" leanllvm_json_tape ||
  fail "tape_flat_zig.o has no relocation to leanllvm_json_tape"
awk '$1 == "exe.entry.symbol" && $2 == "leanllvm_json_tape" && $3 ~ /^[TtWw]$/ { found = 1 }
  END { exit !found }' "$meta" ||
  fail "the recorded executable does not define leanllvm_json_tape"

# --- the recorded fallback rows ---------------------------------------------
refuse=$(obs_line fallback-capacity-refuse)
accept=$(obs_line fallback-capacity-accept)
[ -n "$refuse" ] || fail "public.obs has no fallback-capacity-refuse row"
[ -n "$accept" ] || fail "public.obs has no fallback-capacity-accept row"

expect_field "$refuse" fallback-capacity-refuse coverage fallback
expect_field "$refuse" fallback-capacity-refuse outcome outOfCapacity
expect_field "$refuse" fallback-capacity-refuse ref.status outOfCapacity
expect_field "$refuse" fallback-capacity-refuse nat.status outOfCapacity
expect_field "$refuse" fallback-capacity-refuse ref.count 0
expect_field "$refuse" fallback-capacity-refuse nat.count 0
expect_field "$refuse" fallback-capacity-refuse class agree
expect_field "$refuse" fallback-capacity-refuse limits 2,128,1

expect_field "$accept" fallback-capacity-accept coverage fallback
expect_field "$accept" fallback-capacity-accept outcome ok
expect_field "$accept" fallback-capacity-accept ref.status ok
expect_field "$accept" fallback-capacity-accept nat.status ok
expect_field "$accept" fallback-capacity-accept class agree
expect_field "$accept" fallback-capacity-accept limits 8,128,7
[ "$(field_of "$accept" ref.count)" = "$(field_of "$accept" nat.count)" ] ||
  fail "fallback-capacity-accept ref.count differs from nat.count"
[ "$(field_of "$accept" ref.tokens)" = "$(field_of "$accept" nat.tokens)" ] ||
  fail "fallback-capacity-accept ref.tokens differs from nat.tokens"
[ "$(field_of "$accept" ref.words)" = "$(field_of "$accept" nat.words)" ] ||
  fail "fallback-capacity-accept ref.words differs from nat.words"
nc=$(field_of "$accept" nat.count)
[ "$(field_of "$accept" nat.size)" = "$((16 + 8 * nc))" ] ||
  fail "fallback-capacity-accept nat.size is not 16+8*nat.count"

# Both rows delegate to the producer: max_tokens is below max_input.
for line_name in "fallback-capacity-refuse:$refuse" "fallback-capacity-accept:$accept"; do
  name=${line_name%%:*}
  line=${line_name#*:}
  limits=$(field_of "$line" limits)
  max_input=${limits%%,*}
  rest=${limits#*,}
  max_tokens=${rest##*,}
  [ "$max_tokens" -lt "$max_input" ] ||
    fail "$name limits '$limits' do not satisfy max_tokens < max_input"
done

# The control is not part of the release agreement summary.
all_rows=$(wc -l < "$obs")
[ "$all_rows" -eq 45 ] || fail "public.obs has $all_rows rows, want 45"
bad=$(awk -F'\t' '$1 != "case" { print NR }' "$obs")
[ -z "$bad" ] || fail "public.obs has a non-release row at line $bad"
if grep -q 'producer-refusal' "$obs"; then
  fail "the control's producer-refusal line appears in the release stream"
fi

# --- the control executable, when this checkout carries it -------------------
control=.lake/build/bin/zigolean-releasefast-entry-producer-control
if [ -x "$control" ]; then
  printf '%s\n' "$want_control" > "$tmp/want.control"
  "$control" > "$tmp/got.control" ||
    fail "the producer control exited nonzero"
  cmp -s "$tmp/want.control" "$tmp/got.control" ||
    fail "the producer control printed '$(cat "$tmp/got.control")'"
  printf 'public-fallback: control executable re-ran byte-identically\n'
else
  printf 'public-fallback: control executable absent in this checkout; the recorded control line is verified without rerunning it\n'
fi

printf 'public-fallback: ok control=producer-refusal fallback=2\n'
