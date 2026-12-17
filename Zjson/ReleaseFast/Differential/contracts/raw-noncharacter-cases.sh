#!/usr/bin/env bash
# The five added corpus cases are recorded once and agree: a multibyte prefix
# before a three-byte noncharacter, a supplementary-plane noncharacter, the same
# code point escaped as a surrogate pair, an ordinary high-byte string that
# takes the policy arm and passes, and a malformed escape before a raw
# noncharacter.
#
#   bash Zigolean/ReleaseFast/Differential/contracts/raw-noncharacter-cases.sh
#
# The differential is run into a temporary work directory. The expected summary
# is counted from the tracked comparison table; the per-case offsets are the
# bytes each document contains.
set -euo pipefail

cd "$(dirname "$0")/../../../.."
d=Zigolean/ReleaseFast/Differential
table=$d/cases.tsv
pins=$d/expected/comparisons.tsv
out=$(mktemp -d "${TMPDIR:-/tmp}/r6-raw-noncharacter-cases.XXXXXX")
trap 'rm -rf "$out"' EXIT

fail() { printf 'raw-noncharacter-cases: %s\n' "$*" >&2; exit 1; }

field_of() { # line key
  printf '%s\n' "$1" | tr '\t' '\n' | awk -F= -v k="$2" '$1 == k { print $2; exit }'
}

line_for() { # stream case
  awk -F'\t' -v n="$2" '$1 == "case" && $2 == n { print; exit }' "$1"
}

count_for() { # stream case
  awk -F'\t' -v n="$2" '$1 == "case" && $2 == n { c++ } END { print c + 0 }' "$1"
}

table_count() { # file case -- first tab-separated field equals the case name
  awk -F'\t' -v n="$2" '$1 == n { c++ } END { print c + 0 }' "$1"
}

table_verdict() { # case
  awk -F'\t' -v n="$1" '$1 == n { print $2; exit }' "$pins"
}

meta_value() { # file key
  awk -v k="$2" '$1 == k { print $2; exit }' "$1"
}

expect_fields() { # label line key=value ...
  local label=$1 line=$2 kv k v got
  shift 2
  for kv in "$@"; do
    k=${kv%%=*}
    v=${kv#*=}
    got=$(field_of "$line" "$k")
    [ "$got" = "$v" ] || fail "$label $k is '$got', want '$v'"
  done
}

words_count() { # words string -> number of ordered words
  local w=$1
  if [ -z "$w" ]; then printf '0'; return; fi
  awk -F, '{ print NF }' <<< "$w"
}

names="raw-noncharacter-multibyte-prefix raw-noncharacter-supplementary \
raw-noncharacter-escaped utf8-anyhi-clean raw-noncharacter-precedence"

if ! R6_OUT=$out bash "$d/run.sh" > "$out/run.log" 2>&1; then
  cat "$out/run.log" >&2
  fail "the differential run did not complete"
fi

# Then: both streams observe each added case exactly once.
for name in $names; do
  [ "$(count_for "$out/native.obs" "$name")" -eq 1 ] ||
    fail "the native stream has no single observation line for $name"
  [ "$(count_for "$out/model.obs" "$name")" -eq 1 ] ||
    fail "the model stream has no single observation line for $name"
done

# And: the comparison table records each added case once, agreeing.
for name in $names; do
  [ "$(table_count "$pins" "$name")" -eq 1 ] ||
    fail "the comparison table has no single row for $name"
  verdict=$(table_verdict "$name")
  [ "$verdict" = agree ] || fail "$name verdict is '$verdict', want 'agree'"
done

# And: the corpus table lists each added case once.
for name in $names; do
  [ "$(table_count "$table" "$name")" -eq 1 ] ||
    fail "the corpus table has no single row for $name"
done

# The multibyte prefix puts the three-byte noncharacter at byte 3 while the
# walk aborts on the string that starts at byte 1.
nline=$(line_for "$out/native.obs" raw-noncharacter-multibyte-prefix)
mline=$(line_for "$out/model.obs" raw-noncharacter-multibyte-prefix)
expect_fields "raw-noncharacter-multibyte-prefix native" "$nline" \
  status=invalid reason=noncharacter offset=3 \
  count=0 words= wresult=aborted wreason=sinkAbort woffset=1 \
  wrefuse=noncharacter,3 pfold=agree
expect_fields "raw-noncharacter-multibyte-prefix model" "$mline" \
  status=aborted reason=sinkAbort offset=1 \
  count=0 words= refusal=noncharacter,3 \
  pstatus=invalid preason=noncharacter poffset=3

# The supplementary-plane noncharacter is a single four-byte code point at
# byte 1, refused by both halves at that offset.
nline=$(line_for "$out/native.obs" raw-noncharacter-supplementary)
mline=$(line_for "$out/model.obs" raw-noncharacter-supplementary)
expect_fields "raw-noncharacter-supplementary native" "$nline" \
  status=invalid reason=noncharacter offset=1 \
  count=0 words= wresult=aborted wreason=sinkAbort woffset=1 \
  wrefuse=noncharacter,1 pfold=agree
expect_fields "raw-noncharacter-supplementary model" "$mline" \
  status=aborted reason=sinkAbort offset=1 \
  count=0 words= refusal=noncharacter,1 \
  pstatus=invalid preason=noncharacter poffset=1

# The escaped code point is rejected by the body validator at the opening
# quote's backslash, so the raw walk and the public outcome agree and no
# policy refusal is recorded. The document has no high byte.
nline=$(line_for "$out/native.obs" raw-noncharacter-escaped)
mline=$(line_for "$out/model.obs" raw-noncharacter-escaped)
expect_fields "raw-noncharacter-escaped native" "$nline" \
  arm=nopol status=invalid reason=noncharacter offset=1 \
  count=0 words= wresult=invalid wreason=noncharacter woffset=1 \
  wrefuse=none,0 pfold=agree
expect_fields "raw-noncharacter-escaped model" "$mline" \
  arm=nopol status=invalid reason=noncharacter offset=1 \
  count=0 words= refusal=none,0 \
  pstatus=invalid preason=noncharacter poffset=1

# The clean string's middle dot has a high byte, which takes the policy arm;
# it holds no noncharacter, so both halves accept it with the same words.
nline=$(line_for "$out/native.obs" utf8-anyhi-clean)
mline=$(line_for "$out/model.obs" utf8-anyhi-clean)
expect_fields "utf8-anyhi-clean native" "$nline" \
  arm=pol status=ok reason=none offset=0 wresult=ok wreason=none woffset=0 \
  wrefuse=none,0 pfold=agree
expect_fields "utf8-anyhi-clean model" "$mline" \
  arm=pol status=ok reason=none offset=0 pstatus=ok preason=none poffset=0
nwords=$(field_of "$nline" words)
mwords=$(field_of "$mline" words)
[ -n "$nwords" ] || fail "utf8-anyhi-clean native has no ordered words"
[ "$nwords" = "$mwords" ] ||
  fail "utf8-anyhi-clean words are native '$nwords', model '$mwords'"
[ "$(field_of "$nline" count)" = "$(words_count "$nwords")" ] ||
  fail "utf8-anyhi-clean native count is '$(field_of "$nline" count)', want '$(words_count "$nwords")'"
[ "$(field_of "$mline" count)" = "$(words_count "$mwords")" ] ||
  fail "utf8-anyhi-clean model count is '$(field_of "$mline" count)', want '$(words_count "$mwords")'"

# The malformed escape is refused before the trailing raw noncharacter, so
# both halves report the bad escape at byte 2.
nline=$(line_for "$out/native.obs" raw-noncharacter-precedence)
mline=$(line_for "$out/model.obs" raw-noncharacter-precedence)
expect_fields "raw-noncharacter-precedence native" "$nline" \
  status=invalid reason=badEscape offset=2 \
  count=0 words= wresult=invalid wreason=badEscape woffset=2 \
  wrefuse=none,0 pfold=agree
expect_fields "raw-noncharacter-precedence model" "$mline" \
  status=invalid reason=badEscape offset=2 \
  count=0 words= refusal=none,0 \
  pstatus=invalid preason=badEscape poffset=2

# And: the run's metadata and summary count the whole recorded corpus.
[ "$(meta_value "$out/metadata.txt" corpus.cases)" = 42 ] ||
  fail "corpus.cases is '$(meta_value "$out/metadata.txt" corpus.cases)', want 42"
[ "$(meta_value "$out/metadata.txt" corpus.accept)" = 16 ] ||
  fail "corpus.accept is '$(meta_value "$out/metadata.txt" corpus.accept)', want 16"
[ "$(meta_value "$out/metadata.txt" corpus.reject)" = 20 ] ||
  fail "corpus.reject is '$(meta_value "$out/metadata.txt" corpus.reject)', want 20"
[ "$(meta_value "$out/metadata.txt" corpus.limit)" = 2 ] ||
  fail "corpus.limit is '$(meta_value "$out/metadata.txt" corpus.limit)', want 2"
[ "$(meta_value "$out/metadata.txt" corpus.stage)" = 4 ] ||
  fail "corpus.stage is '$(meta_value "$out/metadata.txt" corpus.stage)', want 4"
[ "$(meta_value "$out/metadata.txt" arm.empty)" = 14 ] ||
  fail "arm.empty is '$(meta_value "$out/metadata.txt" arm.empty)', want 14"
[ "$(meta_value "$out/metadata.txt" arm.nopol)" = 12 ] ||
  fail "arm.nopol is '$(meta_value "$out/metadata.txt" arm.nopol)', want 12"
[ "$(meta_value "$out/metadata.txt" arm.pol)" = 12 ] ||
  fail "arm.pol is '$(meta_value "$out/metadata.txt" arm.pol)', want 12"
[ "$(meta_value "$out/metadata.txt" arm.none)" = 4 ] ||
  fail "arm.none is '$(meta_value "$out/metadata.txt" arm.none)', want 4"

agree=$(awk -F'\t' '!/^#/ && NF && $2 == "agree"' "$pins" | wc -l)
pinned=$(awk -F'\t' '!/^#/ && NF && $2 == "named-divergence"' "$pins" | wc -l)
staged=$(awk -F'\t' '!/^#/ && NF && $2 == "stage-only"' "$pins" | wc -l)
want="compare: $agree agree, $pinned divergences pinned, $staged stage-only"
got=$(grep '^compare:' "$out/compare.txt" | tail -n1)
[ "$got" = "$want" ] || fail "compare summary is '$got', want '$want'"

printf 'raw-noncharacter-cases: ok %s\n' "$want"
