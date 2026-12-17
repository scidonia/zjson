/-
# Public bench: the end-to-end measurement record

This module is the machine-checked record of the V2 end-to-end measurement of
the release executable against the guarded C route on one host. `TestedLane`
names the measured identity, the two gate declarations fix the 1,100,000 ppm
threshold, and the two ratio lists carry the measured per-document ppm values.
`processGatePass` and `walkGatePass` are computed from those lists and proved
with `by decide`, so the recorded gate result is a function of the recorded
rows rather than a hand-written claim.

The measurement itself is a performance observation, not a theorem:

- no fresh simdjson or yyjson comparison is made or claimed
- the historical C figures keep their original build label and are not reproduced
- no comparison with another host, session, or a third executable build is claimed
- no Lean-model execution, allocation or deployment result is claimed
- the process-level gate does not resolve producer-level differences; the in-process arms are reported separately
- this record is an end-to-end measurement of the named release executable against the named C route, not a theorem and not a publicTarget result

The original V1 executable (sha256 `7c1ac599…`) was not measured: the ephemeral
worker holding it was reclaimed, and the reconstitution's executable did not
reproduce that hash. The measured identity is the rebuilt release candidate
(sha256 `69712c88…`, Zig archive `7aa3cfa7…`), which passed the full V1
public-entry differential (45 rows agree, 0 divergences) through the same
corpus before any timing. The per-document ratio lists are filled from
`Benchmark/expected-v2/summary.tsv` after the capture; `checks/verify-e2e.sh`
re-derives that summary and refuses a list whose values or gate result disagree
with it.
-/
set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

/-! ## Measured identity -/

/-- The item this record belongs to. -/
def benchItem : String := "V2"

/-- The repository revision the measurement was made from. -/
def benchBaseRevision : String := "87e66e1"

/-- The measured executable's name. -/
def benchExecutable : String := "zigolean-releasefast-entry-check"

/-- The measured executable's sha256: the rebuilt release candidate, not the
original V1 executable. -/
def benchExecutableSha256 : String :=
  "69712c88bac30d37b48292d5bebaeffaade0c006ff809780b43216f1229e00b2"

/-- The original V1 executable's sha256, retained as provenance. It was not
measured in this run. -/
def benchV1ExecutableSha256 : String :=
  "7c1ac599060422c81d804f4bd503630e045fcba02ae1844c401590411817306b"

/-- The measured identity's class. -/
def benchIdentityClass : String := "rebuilt-release-candidate"

/-- The measured identity's reconstitution provenance. -/
def benchReconstitution : String := "rebuild-87e66e1-pinned-source-path"

/-- The measured executable's path under `$V1_ROOT`. -/
def benchExecutablePath : String :=
  ".lake/build/bin/zigolean-releasefast-entry-check"

/-- The Zig archive linked into the measured executable. -/
def benchArchiveZigSha256 : String :=
  "7aa3cfa700177e32190c562ac5441052111b4e18d18c2b8a0d362fb2c194f9e9"

/-- The original V1 Zig archive's sha256, retained as provenance. Its C objects
all match the measured archives except the path-dependent `walk_fast.o`. -/
def benchV1ArchiveZigSha256 : String :=
  "16ac36bed290e61c029407756f21688d00ea9cf7fcfba318aa90e9612a1067a3"

/-- The baseline archive whose committed producer is the C route's producer. -/
def benchArchiveBaselineSha256 : String :=
  "7f4fb026e12d56f3f6b59eceace8e02154ae53016472ddbaf1c2cfaf84f1ae09"

/-- The V1 link response file the C route substitutes exactly one token in. -/
def benchResponseSha256 : String :=
  "db09b1df9ed13648bb8018cb091c2308dc5c96223641153eeb577b3b8942402f"

/-- The published in-process driver source. -/
def benchDriverPath : String := "kernel/json/bench/baseline.c"

/-- The published in-process driver source's sha256. -/
def benchDriverSha256 : String :=
  "5b19d65cf2df221b6c1f1874064e7fa6ba71f49ad8f3c09fe2051ba9f3a63b4d"

theorem benchExecutableSha256_literal :
    benchExecutableSha256 =
      "69712c88bac30d37b48292d5bebaeffaade0c006ff809780b43216f1229e00b2" :=
  rfl

theorem benchV1ExecutableSha256_literal :
    benchV1ExecutableSha256 =
      "7c1ac599060422c81d804f4bd503630e045fcba02ae1844c401590411817306b" :=
  rfl

theorem benchArchiveZigSha256_literal :
    benchArchiveZigSha256 =
      "7aa3cfa700177e32190c562ac5441052111b4e18d18c2b8a0d362fb2c194f9e9" :=
  rfl

theorem benchV1ArchiveZigSha256_literal :
    benchV1ArchiveZigSha256 =
      "16ac36bed290e61c029407756f21688d00ea9cf7fcfba318aa90e9612a1067a3" :=
  rfl

theorem benchArchiveBaselineSha256_literal :
    benchArchiveBaselineSha256 =
      "7f4fb026e12d56f3f6b59eceace8e02154ae53016472ddbaf1c2cfaf84f1ae09" :=
  rfl

theorem benchDriverSha256_literal :
    benchDriverSha256 =
      "5b19d65cf2df221b6c1f1874064e7fa6ba71f49ad8f3c09fe2051ba9f3a63b4d" :=
  rfl

/-! ## The two gate declarations -/

/-- The end-to-end gate threshold in parts per million: the existing 1.10x C
threshold applied to total process time, per document and corpus median. -/
def processGatePpm : Nat := 1100000

/-- The walk-gate threshold in parts per million: the existing R7 rule, corpus
median of the per-document walk ratios, with named permitted exceptions. -/
def walkGatePpm : Nat := 1100000

theorem processGate_declared : processGatePpm = 1100000 := rfl

theorem walkGate_declared : walkGatePpm = 1100000 := rfl

/-! ## The aggregation as a function of the recorded lists -/

/-- Insert one value into a sorted list. -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

/-- Insertion sort on a concrete list of natural numbers. -/
def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

/-- The median of a list of natural numbers: the middle value for an odd
length, the integer mean of the two middle values for an even length, and zero
for the empty list. -/
def ppmMedian (xs : List Nat) : Nat :=
  let s := sortNat xs
  let n := s.length
  if n = 0 then 0
  else if n % 2 = 1 then s.getD (n / 2) 0
  else (s.getD (n / 2 - 1) 0 + s.getD (n / 2) 0) / 2

/-- Every recorded ratio is at or below the threshold. -/
def ppmAllWithin (threshold : Nat) (rows : List (String × Nat)) : Bool :=
  rows.all (fun r => decide (r.2 ≤ threshold))

/-- The recorded ratios' median is at or below the threshold. -/
def ppmMedianWithin (threshold : Nat) (rows : List (String × Nat)) : Bool :=
  decide (ppmMedian (rows.map (fun r => r.2)) ≤ threshold)

/-- The documents whose recorded ratio is above the threshold, in list order. -/
def beyondGate (threshold : Nat) (rows : List (String × Nat)) : List String :=
  (rows.filter (fun r => !decide (r.2 ≤ threshold))).map (fun r => r.1)



/-! ## The measured per-document ratios -/

/-- Per-document end-to-end ratio, release executable over C route, in parts per
million, one row per corpus document. -/
def processRatiosPpm : List (String × Nat) :=
  [
  ("api-64k.json", 1006644),
  ("log-64k.json", 1005204),
  ("escaped-1m.json", 1004678),
  ("nested-1m.json", 1004428),
  ("dense-1m.json", 1003585),
  ("numeric-1m.json", 1002562),
  ("geo-64k.json", 999771),
  ("unicode-32k.json", 999224),
  ("config-16k.json", 998394),
  ("escaped-32k.json", 994365),
  ]

/-- Per-document walk ratio, `walk-zig` over `walk-flat`, in parts per million,
one row per corpus document. -/
def walkRatiosPpm : List (String × Nat) :=
  [
  ("dense-1m.json", 1089313),
  ("config-16k.json", 990642),
  ("escaped-32k.json", 987360),
  ("escaped-1m.json", 968694),
  ("log-64k.json", 965556),
  ("unicode-32k.json", 931422),
  ("nested-1m.json", 875490),
  ("api-64k.json", 870336),
  ("numeric-1m.json", 785301),
  ("geo-64k.json", 731958),
  ]

/-- The end-to-end gate: every recorded document and the corpus median within
the declared threshold. -/
def processGatePass : Bool :=
  ppmAllWithin processGatePpm processRatiosPpm &&
    ppmMedianWithin processGatePpm processRatiosPpm

/-- The walk gate: the corpus median within the declared threshold, with named
exceptions permitted by the R7 rule. -/
def walkGatePass : Bool :=
  ppmMedianWithin walkGatePpm walkRatiosPpm

set_option maxRecDepth 1000000 in
theorem processGate : processGatePass = true := by decide

set_option maxRecDepth 1000000 in
theorem walkGate : walkGatePass = true := by decide

/-! ## Non-claims -/

/-- The sentences this record does not go beyond. -/
def benchNonClaims : List String :=
  [ "no fresh simdjson or yyjson comparison is made or claimed"
  , "the historical C figures keep their original build label and are not reproduced"
  , "no comparison with another host, session, or a third executable build is claimed"
  , "no Lean-model execution, allocation or deployment result is claimed"
  , "the process-level gate does not resolve producer-level differences; the in-process arms are reported separately"
  , "this record is an end-to-end measurement of the named release executable against the named C route, not a theorem and not a publicTarget result" ]

set_option maxRecDepth 1000000 in
theorem benchNonClaims_named :
    benchNonClaims.all (fun s => decide (s ≠ "")) = true := by decide

set_option maxRecDepth 1000000 in
theorem benchNonClaims_count : benchNonClaims.length = 6 := by decide

/-! ## Guards -/

#guard processGatePpm = 1100000
#guard walkGatePpm = 1100000
#guard benchNonClaims.length = 6

#print axioms processGate_declared
#print axioms walkGate_declared
#print axioms benchNonClaims_named
#print axioms benchNonClaims_count
#print axioms processGate
#print axioms walkGate

end Zjson.ReleaseFast.Public
