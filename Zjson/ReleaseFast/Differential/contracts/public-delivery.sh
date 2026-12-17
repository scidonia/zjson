#!/usr/bin/env bash
# The delivery record's non-claims name only what remains unbuilt, and the edit
# that removed the executable-build and public-entry-differential claims touches
# nothing else in the file.
#
#   bash Zigolean/ReleaseFast/Differential/contracts/public-delivery.sh
#
# The edited module is compared with its base revision line by line; only the
# two non-claim removals, their statements, the dependent non-claim list, the
# statement list, the open-items theorem and the docstrings may differ.  The
# edit is authorized by the differential record: the scenario requires
# expected-public/ and a passing public-compare.sh.  The Lean elaboration and
# axiom census run only when this checkout carries a local Lean build; a
# checkout without one reports the skip rather than a pass.
set -euo pipefail
export LC_ALL=C

cd "$(dirname "$0")/../../../.."
d=Zigolean/ReleaseFast/Differential
exp=$d/expected-public
subject=Zigolean/ReleaseFast/Public/Delivery.lean
base=256f2384ed6da27e75c17e075a1b880833274adb
tmp=$(mktemp -d "${TMPDIR:-/tmp}/public-delivery.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fail() { printf 'public-delivery: %s\n' "$*" >&2; exit 1; }

[ -f "$subject" ] || fail "missing $subject"
if grep -q 'noExecutableBuild' "$subject"; then
  fail "Delivery.lean still carries noExecutableBuild"
fi
if grep -q 'noPublicEntryDifferential' "$subject"; then
  fail "Delivery.lean still carries noPublicEntryDifferential"
fi

# --- the remaining non-claims -----------------------------------------------
sed -n '/^inductive DeliveryNonClaim where/,/^deriving/p' "$subject" |
  sed -n 's/^  | \(no[A-Za-z]*\)$/\1/p' > "$tmp/constructors.got"
cat > "$tmp/constructors.want" <<'EOF'
noCompiledObjectRelation
noZigLoweringTheorem
noAdapterMemoryIdentity
noEndToEndBenchmark
EOF
if ! diff -u "$tmp/constructors.want" "$tmp/constructors.got" > "$tmp/constructors.diff"; then
  cat "$tmp/constructors.diff" >&2
  fail "DeliveryNonClaim does not carry exactly the four remaining constructors"
fi

sed -n '/^def deliveryNonClaims : List DeliveryNonClaim :=/,/^$/p' "$subject" |
  grep -o '\.no[A-Za-z]*' | sed 's/^\.//' > "$tmp/claims.got"
cat > "$tmp/claims.want" <<'EOF'
noCompiledObjectRelation
noZigLoweringTheorem
noAdapterMemoryIdentity
noEndToEndBenchmark
EOF
if ! diff -u "$tmp/claims.want" "$tmp/claims.got" > "$tmp/claims.diff"; then
  cat "$tmp/claims.diff" >&2
  fail "deliveryNonClaims does not list exactly the four remaining non-claims"
fi

sed -n '/^theorem deliveryNonClaims_statements :/,/^  rfl$/p' "$subject" |
  grep -o '"[^"]*"' | sed 's/^"//; s/"$//' > "$tmp/statements.got"
cat > "$tmp/statements.want" <<'EOF'
no theorem relates the model or the ABI record to a compiled C object's memory and registers
no theorem relates the pinned source to the Zig compiler's lowering
no theorem identifies the model-side adapter rendering with the compiled adapter's opaque exposure
no end-to-end benchmark of the public Lean call is measured
EOF
if ! diff -u "$tmp/statements.want" "$tmp/statements.got" > "$tmp/statements.diff"; then
  cat "$tmp/statements.diff" >&2
  fail "deliveryNonClaims_statements lists statements other than the four remaining non-claims"
fi

open_block=$(sed -n '/^theorem deliveryNonClaims_openItems :/,/^$/p' "$subject" | sed '/^$/d')
want_open=$'theorem deliveryNonClaims_openItems :\n    .noEndToEndBenchmark ∈ deliveryNonClaims := by decide'
[ "$open_block" = "$want_open" ] ||
  fail "deliveryNonClaims_openItems does not name exactly .noEndToEndBenchmark: $open_block"

# --- the public-target docstring --------------------------------------------
doc=$(awk '/^\/-- The public target follows/ { p = 1 } p { print } p && /-\/$/ { exit }' "$subject")
[ -n "$doc" ] || fail "publicTarget_of_delivery has no docstring"
printf '%s' "$doc" | grep -qF 'Zigolean/ReleaseFast/Differential/PUBLIC-RECORD.md' ||
  fail "the publicTarget_of_delivery docstring does not point to PUBLIC-RECORD.md"
if printf '%s' "$doc" | grep -qF 'no executable build'; then
  fail "the publicTarget_of_delivery docstring still claims the executable build absent"
fi

# --- the edit against the base revision -------------------------------------
command -v git >/dev/null 2>&1 || fail "git is not available to read the base revision"
git rev-parse --git-dir >/dev/null 2>&1 || fail "not a git checkout; cannot compare $subject with $base"
git show "$base:$subject" > "$tmp/Delivery.base.lean" ||
  fail "cannot read $subject at $base"

diff -u "$tmp/Delivery.base.lean" "$subject" > "$tmp/Delivery.diff" || true
awk 'NR > 2 && /^-/ { sub(/^-/, ""); print }' "$tmp/Delivery.diff" > "$tmp/removed.got"
awk 'NR > 2 && /^\+/ { sub(/^\+/, ""); print }' "$tmp/Delivery.diff" > "$tmp/added.got"

cat > "$tmp/removed.want" <<'EOF'
is not built, related, measured or claimed.
contracts. This claims no executable build, no differential and no benchmark. -/
/-- The entry's non-claims: what this item does not build, relate, measure or
  | noExecutableBuild
  | noPublicEntryDifferential
  | .noExecutableBuild =>
      "no executable is built by this item; the Lean entry is not executable because the native producer is an opaque extern"
  | .noPublicEntryDifferential =>
      "no differential runs through the public entry"
  [.noExecutableBuild, .noCompiledObjectRelation, .noZigLoweringTheorem,
   .noAdapterMemoryIdentity, .noPublicEntryDifferential, .noEndToEndBenchmark]
      [ "no executable is built by this item; the Lean entry is not executable because the native producer is an opaque extern"
      , "no theorem relates the model or the ABI record to a compiled C object's memory and registers"
      , "no differential runs through the public entry"
/-- The two open measurement items are named, and this record claims neither. -/
    .noPublicEntryDifferential ∈ deliveryNonClaims ∧
      .noEndToEndBenchmark ∈ deliveryNonClaims :=
  ⟨by decide, by decide⟩
EOF
cat > "$tmp/added.want" <<'EOF'
is not related, measured or claimed.
contracts. This claims no end-to-end benchmark; the executable build and the
public-entry differential are recorded in
`Zigolean/ReleaseFast/Differential/PUBLIC-RECORD.md`. -/
/-- The entry's non-claims: what this record does not relate, measure or
  [.noCompiledObjectRelation, .noZigLoweringTheorem, .noAdapterMemoryIdentity,
   .noEndToEndBenchmark]
      [ "no theorem relates the model or the ABI record to a compiled C object's memory and registers"
/-- The remaining open measurement item is named, and this record claims it
not. -/
    .noEndToEndBenchmark ∈ deliveryNonClaims := by decide
EOF

for kind in removed added; do
  sort "$tmp/$kind.want" > "$tmp/$kind.want.sorted"
  sort "$tmp/$kind.got" > "$tmp/$kind.got.sorted"
  if ! diff -u "$tmp/$kind.want.sorted" "$tmp/$kind.got.sorted" > "$tmp/$kind.delta"; then
    cat "$tmp/$kind.delta" >&2
    fail "Delivery.lean changes $kind lines outside the permitted non-claim hunks"
  fi
done

# --- the authorizing differential record ------------------------------------
[ -f "$exp/public.obs" ] || fail "missing expected-public/public.obs"
[ -f "$exp/metadata.txt" ] || fail "missing expected-public/metadata.txt"
if ! PUBLIC_OBS=$exp/public.obs bash "$d/public-compare.sh" > "$tmp/compare.txt" 2>&1; then
  cat "$tmp/compare.txt" >&2
  fail "the public-entry differential does not agree"
fi
grep -qxF 'compare: 45 rows agree, 0 divergences' "$tmp/compare.txt" ||
  fail "the public-entry differential did not report 45 agreeing rows"

# --- elaboration and axiom census -------------------------------------------
if ! command -v lake >/dev/null 2>&1 || ! command -v lean >/dev/null 2>&1; then
  fail "lake/lean not on PATH; cannot run the elaboration and axiom census"
fi
if [ -d .lake/build/lib/lean ]; then
  lake env lean "$subject" > "$tmp/axioms.txt" 2>&1 || {
    cat "$tmp/axioms.txt" >&2
    fail "Delivery.lean did not elaborate"
  }
  if grep -q 'sorryAx' "$tmp/axioms.txt"; then
    cat "$tmp/axioms.txt" >&2
    fail "the delivery record depends on sorryAx"
  fi
  bad=$(grep -o '\[[^]]*\]' "$tmp/axioms.txt" |
    tr -d '[]' | tr ',' '\n' | sed 's/^ *//; s/ *$//' |
    grep -Ev '^(propext|Classical\.choice|Quot\.sound|)$' | sort -u || true)
  [ -z "$bad" ] || fail "unexpected axiom(s): $bad"
  printf 'public-delivery: elaborated; axioms propext, Classical.choice, Quot.sound only\n'
else
  printf 'public-delivery: elaboration and axiom census skipped: no local Lean build in this checkout (verify-public.sh is the full reproduction)\n'
fi

printf 'public-delivery: ok nonclaims=4 openItems=1 differential=45/45\n'
