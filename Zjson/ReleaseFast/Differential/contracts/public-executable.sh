#!/usr/bin/env bash
# The ReleaseFast public-entry build declares two executables additively, and
# the tracked build record describes the archive composition, the link
# selection, the executable identity and the helper definitions that the lane
# produced.
#
#   bash Zigolean/ReleaseFast/Differential/contracts/public-executable.sh
#
# The executable, archive and objects are build outputs, not tracked files.
# When they are present in the checkout they are checked against the record;
# when they are absent (a checkout that only carries the tracked record) the
# record's identity fields, the source hashes and the build configuration are
# checked instead.  The scenario never builds anything.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
d=Zigolean/ReleaseFast/Differential
exp=$d/expected-public
meta=$exp/metadata.txt
base=256f2384ed6da27e75c17e075a1b880833274adb
tmp=$(mktemp -d "${TMPDIR:-/tmp}/public-executable.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fail() { printf 'public-executable: %s\n' "$*" >&2; exit 1; }

[ -f "$meta" ] || fail "missing expected-public/metadata.txt"

meta_value() { # key
  awk -v k="$1" '$1 == k { sub(/^[^ \t]+[ \t]+/, ""); print; exit }' "$meta"
}

is_sha() { printf '%s' "$1" | grep -Eq '^[0-9a-f]{64}$'; }

# --- build configuration -----------------------------------------------------
check_exe_block() { # name root linkargs
  local name=$1 root=$2 link=$3 ln
  ln=$(grep -nx "name = \"$name\"" lakefile.toml | cut -d: -f1)
  [ -n "$ln" ] || fail "lakefile.toml declares no $name executable"
  [ "$(sed -n "$((ln - 1))p" lakefile.toml)" = '[[lean_exe]]' ] ||
    fail "$name is not declared by a [[lean_exe]] block"
  [ "$(sed -n "$((ln + 1))p" lakefile.toml)" = "root = \"$root\"" ] ||
    fail "$name root is '$(sed -n "$((ln + 1))p" lakefile.toml)', want 'root = \"$root\"'"
  [ "$(sed -n "$((ln + 2))p" lakefile.toml)" = "moreLinkArgs = [\"$link\"]" ] ||
    fail "$name moreLinkArgs is '$(sed -n "$((ln + 2))p" lakefile.toml)', want 'moreLinkArgs = [\"$link\"]'"
}

check_exe_block zigolean-releasefast-entry-check \
  Zigolean.ReleaseFast.Differential.PublicEntryRunner \
  .lake/build/releasefast-public/libnative_tape_zig.a
check_exe_block zigolean-releasefast-entry-producer-control \
  Zigolean.ReleaseFast.Differential.PublicEntryProducerControl \
  .lake/build/releasefast-public-control/fake_producer.o

exe_blocks=$(grep -cx '\[\[lean_exe\]\]' lakefile.toml || true)
[ "$exe_blocks" -eq 2 ] || fail "lakefile.toml has $exe_blocks [[lean_exe]] blocks, want 2"
[ "$(meta_value build.moreLinkArgs.entry)" = '.lake/build/releasefast-public/libnative_tape_zig.a' ] ||
  fail "the record's entry moreLinkArgs is not the Zig archive"
[ "$(meta_value build.moreLinkArgs.control)" = '.lake/build/releasefast-public-control/fake_producer.o' ] ||
  fail "the record's control moreLinkArgs is not the fake producer object"

command -v git >/dev/null 2>&1 || fail "git is not available to read the base revision"
git rev-parse --git-dir >/dev/null 2>&1 || fail "not a git checkout; cannot compare lakefile.toml with $base"
git show "$base:lakefile.toml" > "$tmp/lakefile.base.toml" ||
  fail "cannot read lakefile.toml at $base"
git show "$base:lake-manifest.json" > "$tmp/lake-manifest.base.json" ||
  fail "cannot read lake-manifest.json at $base"

# Additive: no removed or rewritten line, and the existing sections keep their
# count.  A new [[require]], [[lean_lib]] or defaultTargets block is a change.
diff -u "$tmp/lakefile.base.toml" lakefile.toml > "$tmp/lakefile.diff" || true
if awk 'NR > 2 && /^-/ { found = 1 } END { exit !found }' "$tmp/lakefile.diff"; then
  cat "$tmp/lakefile.diff" >&2
  fail "lakefile.toml removes or rewrites a base line"
fi
for section in '\[\[require\]\]' '\[\[lean_lib\]\]'; do
  b=$(grep -cx "$section" "$tmp/lakefile.base.toml" || true)
  c=$(grep -cx "$section" lakefile.toml || true)
  [ "$b" = "$c" ] || fail "lakefile.toml changed its $section block count from $b to $c"
done
if grep -q '^defaultTargets' lakefile.toml; then
  base_default=$(grep '^defaultTargets' "$tmp/lakefile.base.toml" || true)
  cur_default=$(grep '^defaultTargets' lakefile.toml || true)
  [ "$cur_default" = "$base_default" ] ||
    fail "lakefile.toml changed defaultTargets from '$base_default' to '$cur_default'"
  case $cur_default in
    *zigolean-releasefast-entry*) fail "an executable is a default build target" ;;
  esac
fi
cmp -s "$tmp/lake-manifest.base.json" lake-manifest.json ||
  fail "lake-manifest.json differs from $base"

# --- recorded source identity ------------------------------------------------
check_source() { # repository-relative path
  local want got
  want=$(awk -v p="$1" '$1 == "source.sha256" && $2 == p { print $3; exit }' "$meta")
  [ -n "$want" ] || fail "metadata records no source.sha256 for $1"
  got=$(sha256sum "$1" | cut -d' ' -f1)
  [ "$got" = "$want" ] || fail "source.sha256 for $1 is $want, the file is $got"
}
check_source lakefile.toml
check_source "$d/public-cases.tsv"
check_source "$d/PublicEntryRunner.lean"
check_source "$d/PublicEntryProducerControl.lean"
check_source "$d/controls/fake_producer.c"
check_source "$d/public-build.sh"

# --- recorded artifact identity ---------------------------------------------
[ "$(meta_value metadata.version)" = 1 ] || fail "metadata.version is not 1"

want_baseline='s1_block.o,entry.o,escape.o,utf8.o,tape_native.o,tape_flat.o,tape_flat_delivery.o,tape_flat_walk_nopol.o,tape_flat_walk_pol.o,tape_flat_walk_empty.o,tape_flat_walk_delivery_nopol.o,tape_flat_walk_delivery_pol.o,tape_abi.o'
want_zig='s1_block.o,entry.o,escape.o,utf8.o,tape_native.o,tape_flat.o,tape_flat_delivery.o,tape_flat_walk_nopol.o,tape_flat_walk_pol.o,tape_flat_walk_empty.o,tape_flat_walk_delivery_nopol.o,tape_flat_walk_delivery_pol.o,tape_abi_zig.o,tape_flat_zig.o,c_helpers.o,walk_fast.o'

got_baseline=$(meta_value archive.baseline.members)
got_zig=$(meta_value archive.zig.members)
[ "$got_baseline" = "$want_baseline" ] || fail "recorded baseline archive members: $got_baseline"
[ "$got_zig" = "$want_zig" ] || fail "recorded Zig archive members: $got_zig"
[ "$(printf '%s' "$got_baseline" | awk -F, '{ print NF }')" -eq 13 ] ||
  fail "the record lists $(printf '%s' "$got_baseline" | awk -F, '{ print NF }') baseline members, want 13"
[ "$(printf '%s' "$got_zig" | awk -F, '{ print NF }')" -eq 16 ] ||
  fail "the record lists $(printf '%s' "$got_zig" | awk -F, '{ print NF }') Zig members, want 16"
if printf '%s' "$got_zig" | tr ',' '\n' | grep -qx 'tape_abi.o'; then
  fail "the recorded Zig archive still carries tape_abi.o"
fi
printf '%s' "$got_zig" | tr ',' '\n' | grep -qx 'tape_abi_zig.o' ||
  fail "the recorded Zig archive lacks tape_abi_zig.o"

for key in archive.baseline.sha256 archive.zig.sha256 exe.entry.sha256 exe.control.sha256; do
  is_sha "$(meta_value "$key")" || fail "metadata.$key is not a sha256"
done
[ "$(meta_value archive.baseline.path)" = '.lake/build/releasefast-public/libnative_tape_baseline.a' ] ||
  fail "recorded baseline archive path is '$(meta_value archive.baseline.path)'"
[ "$(meta_value archive.zig.path)" = '.lake/build/releasefast-public/libnative_tape_zig.a' ] ||
  fail "recorded Zig archive path is '$(meta_value archive.zig.path)'"
[ "$(meta_value exe.entry.path)" = '.lake/build/bin/zigolean-releasefast-entry-check' ] ||
  fail "recorded executable path is '$(meta_value exe.entry.path)'"
[ "$(meta_value exe.control.path)" = '.lake/build/bin/zigolean-releasefast-entry-producer-control' ] ||
  fail "recorded control path is '$(meta_value exe.control.path)'"

for obj in tape_abi_zig.o tape_flat_zig.o c_helpers.o walk_fast.o tape_flat.o tape_native.o; do
  is_sha "$(awk -v o="$obj" '$1 == "object.sha256" && $2 == o { print $3; exit }' "$meta")" ||
    fail "metadata records no sha256 for object $obj"
done

has_token() { # comma list, exact token
  printf '%s' "$1" | tr ',' '\n' | grep -qxF -- "$2"
}
has_reloc() { # comma list, token prefix (a symbol name with an addend)
  printf '%s' "$1" | tr ',' '\n' | grep -qF -- "$2-"
}

abi_undef=$(meta_value linkselection.tape_abi_zig.undefined)
abi_reloc=$(meta_value linkselection.tape_abi_zig.relocations)
flat_undef=$(meta_value linkselection.tape_flat_zig.undefined)
flat_reloc=$(meta_value linkselection.tape_flat_zig.relocations)

has_token "$abi_undef" leanllvm_json_tape_flat_zig ||
  fail "tape_abi_zig.o does not reference leanllvm_json_tape_flat_zig"
has_reloc "$abi_reloc" leanllvm_json_tape_flat_zig ||
  fail "tape_abi_zig.o has no relocation to leanllvm_json_tape_flat_zig"
if has_token "$abi_undef" leanllvm_json_tape_flat; then
  fail "tape_abi_zig.o still references the baseline leanllvm_json_tape_flat"
fi
has_token "$flat_undef" leanllvm_json_tape ||
  fail "tape_flat_zig.o does not reference the committed producer leanllvm_json_tape"
has_reloc "$flat_reloc" leanllvm_json_tape ||
  fail "tape_flat_zig.o has no relocation to leanllvm_json_tape"

has_symbol() { # symbol name
  awk -v s="$1" '$1 == "exe.entry.symbol" && $2 == s && $3 ~ /^[TtWw]$/ { found = 1 } END { exit !found }' "$meta"
}
for sym in leanllvm_json_tape_native leanllvm_json_tape_flat_zig \
    leanllvm_json_zig_walk_val_nopol leanllvm_json_zig_walk_val_pol \
    leanllvm_json_zig_walk_empty leanllvm_json_tape; do
  has_symbol "$sym" || fail "the recorded executable does not define $sym"
done

# --- build artifacts, when this checkout carries them ------------------------
baseline=$(meta_value archive.baseline.path)
archive=$(meta_value archive.zig.path)
entry=$(meta_value exe.entry.path)
control=$(meta_value exe.control.path)
obj_dir=.lake/build/releasefast-public/obj
objects="tape_abi_zig.o tape_flat_zig.o c_helpers.o walk_fast.o tape_flat.o tape_native.o"

present=0
total=0
for f in "$baseline" "$archive" "$entry" "$control" $obj_dir/tape_abi_zig.o \
    $obj_dir/tape_flat_zig.o $obj_dir/c_helpers.o $obj_dir/walk_fast.o \
    $obj_dir/tape_flat.o $obj_dir/tape_native.o; do
  total=$((total + 1))
  if [ -e "$f" ]; then present=$((present + 1)); fi
done

if [ "$present" -eq 0 ]; then
  printf 'public-executable: build artifacts absent in this checkout; the record was produced on the release lane and is verified below without rebuilding\n'
elif [ "$present" -ne "$total" ]; then
  fail "the checkout carries $present of $total build artifacts; a partial build cannot be checked"
else
  check_sha() { # path recorded
    local got
    got=$(sha256sum "$1" | cut -d' ' -f1)
    [ "$got" = "$2" ] || fail "sha256 of $1 is $got, record says $2"
  }
  check_sha "$baseline" "$(meta_value archive.baseline.sha256)"
  check_sha "$archive" "$(meta_value archive.zig.sha256)"
  check_sha "$entry" "$(meta_value exe.entry.sha256)"
  check_sha "$control" "$(meta_value exe.control.sha256)"

  baseline_members=$(ar t "$baseline" | paste -sd, -)
  zig_members=$(ar t "$archive" | paste -sd, -)
  [ "$baseline_members" = "$want_baseline" ] || fail "baseline archive members: $baseline_members"
  [ "$zig_members" = "$want_zig" ] || fail "Zig archive members: $zig_members"
  if ar t "$archive" | grep -qx 'tape_abi.o'; then
    fail "the Zig archive still carries tape_abi.o"
  fi

  for obj in $objects; do
    check_sha "$obj_dir/$obj" \
      "$(awk -v o="$obj" '$1 == "object.sha256" && $2 == o { print $3; exit }' "$meta")"
  done
  printf 'public-executable: artifacts match the record (archive, objects, executable, control)\n'
fi

printf 'public-executable: ok targets=2 baseline=13 zig=16 executables=2\n'
