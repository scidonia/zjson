#!/usr/bin/env bash
# Verify every pinned Zig/CPython slice in slices.tsv against the checkout:
# path exists, line count and file sha256 match, the inclusive line range's
# sha256 matches, a symbol needle appears in the range, and the Lean
# SourceSlices manifest contains the same path, symbol and hashes.
set -u
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
manifest="$root/Zigolean/MemoryBridge/checks/slices.tsv"
fail=0
count=0
while IFS=$'\t' read -r path start end sym slice_sha file_sha file_lines; do
  [ -n "$path" ] || continue
  count=$((count + 1))
  full="$root/$path"
  if [ ! -f "$full" ]; then
    echo "FAIL:$count:$path: missing" >&2
    fail=1
    continue
  fi
  actual_lines=$(wc -l < "$full" | tr -d ' ')
  if [ "$actual_lines" != "$file_lines" ]; then
    echo "FAIL:$count:$path: lines $actual_lines != $file_lines" >&2
    fail=1
  fi
  actual_file_sha=$(sha256sum "$full" | cut -d' ' -f1)
  if [ "$actual_file_sha" != "$file_sha" ]; then
    echo "FAIL:$count:$path: file sha $actual_file_sha != $file_sha" >&2
    fail=1
  fi
  actual_slice_sha=$(sed -n "${start},${end}p" "$full" | sha256sum | cut -d' ' -f1)
  if [ "$actual_slice_sha" != "$slice_sha" ]; then
    echo "FAIL:$count:$path:$start-$end: slice sha $actual_slice_sha != $slice_sha" >&2
    fail=1
  fi
  case "$sym" in
    "Scratch.ensure") needle="fn ensure" ;;
    "Sink.grow") needle="fn grow" ;;
    "Owner/Buffer.ensure") needle="Buffer" ;;
    "StrKind.ofMaxChar") needle="ofMaxChar" ;;
    "PyHashT/hashScalar") needle="hashScalar" ;;
    *) needle="$sym" ;;
  esac
  if ! sed -n "${start},${end}p" "$full" | grep -Fq "$needle"; then
    echo "FAIL:$count:$path:$start-$end: symbol needle $needle not found" >&2
    fail=1
  fi
  if ! grep -Fq "\"$path\"" "$root/Zigolean/MemoryBridge/SourceSlices.lean" ||
     ! grep -Fq "\"$sym\"" "$root/Zigolean/MemoryBridge/SourceSlices.lean" ||
     ! grep -Fq "\"$slice_sha\"" "$root/Zigolean/MemoryBridge/SourceSlices.lean" ||
     ! grep -Fq "\"$file_sha\"" "$root/Zigolean/MemoryBridge/SourceSlices.lean"; then
    echo "FAIL:$count:$path: SourceSlices.lean manifest out of sync" >&2
    fail=1
  fi
  if [ "$start" -gt "$end" ] || [ "$end" -gt "$actual_lines" ]; then
    echo "FAIL:$count:$path:$start-$end: range outside $actual_lines lines" >&2
    fail=1
  fi
done < "$manifest"
if [ "$fail" -ne 0 ]; then
  echo "anchors: FAIL ($count slices checked)" >&2
  exit 1
fi
echo "anchors: OK $count slices path/range/symbol/file-sha/slice-sha verified"
