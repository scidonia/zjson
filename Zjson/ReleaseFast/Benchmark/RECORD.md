# ReleaseFast walk benchmark record

## Status

Recorded run, captured UTC 2026-12-05T19:09:05Z–19:10:34Z on the worker
`nixos` (host digest
`08c02b3c1b0449638f49898630c4d487acc645ccd35091d7258252ab1d8cb302`). Every
number below comes from this run's `expected/summary.tsv`,
`expected/rates-*.tsv`, and `expected/metadata.txt`, except the explicitly
labelled Historical context table, which is not this run's measurement; none is
estimated or carried over from another run.

The historical T4 record was captured on a different machine (Intel Xeon
Platinum 8581C, host digest `4259977f…`, 2026-12-04). This run's host is an
AMD EPYC 9B45; the two runs are separate measurements and no delta between
them is presented as a paired change.

## What this measures

A harness walk-arm timing comparison on one quiet host. The two timed regions
are the `walk-zig` region (the pinned Zig walk object,
`kernel/json/zig/walk_matched.zig` importing `walk.zig`) and the `walk-flat`
region (the shipped C walk object). Both run inside the same C stage-1 harness,
at the same staging defines and `FLAT_VALIDATE=1`; only the walk object differs.
The two arms interleave within each repetition in rotated order, one process per
document, with five rounds of twenty-one repetitions on CPU 0 after one warm-up.
Before timing each document the driver checks that both arms return the same
outcome; a mismatch is a fault, not a measurement.

Both optimization variants of the pinned build are recorded: `ReleaseFast` and
`ReleaseSafe`. The benchmark measures the walk and the tape words written, not a
serialization writer: this repository defines no separate JSON-serialization
timing harness.

This is walk-only. The comparison is not a whole-producer or parity-lane
measurement, and it is not a measurement of the Zig entry through the Lean
public API: the harness's `native-entry` arm is the C producer from the
pinned native-tape archive, while the Zig walk is wired only as the `walk-zig`
arm behind the C stage-1 harness. `TAPE_ABI_ZIG=0` remains the default.

Corpus: ten valid documents (`expected/manifest.tsv`, manifest sha256
`890bda80e88f40e3b916591b31191e68978c7be3f804360042b406668163c3a2`) and
eighteen refusal documents (`expected/refusals.tsv`, sha256
`1ebe601d1344a95a88c7f84eaca04836c41bb8fd6d81f0723490b9c3f1236031`). The
refusal documents are timed separately and excluded from every ratio and
aggregate; all eighteen show identical outcomes in both arms (`REFUSALS` rows in
`expected/summary.tsv`).

## What this does not measure

- no Zig-through-public-Lean-entry ratio is claimed
- the only available comparison is the existing C harness, not the Zig entry
- the reported ratios are harness walk-arm measurements, not a Zig-versus-C entry result
- no fresh simdjson or yyjson comparison is claimed
- the recorded competitor figures compare the Lean-LLVM producer, not the Zig walk
- no deployment or default-route result is claimed

Also: no Lean-model execution is measured, no absolute time from this run is
compared with any other session, and no historical ratio is reproduced.

The competitor figures quoted below are labelled historical context. They come
from the Lean-LLVM tree at the pinned commit, not from this run, and the record
does not reproduce them. The only in-tree simdjson comparator is a C pipeline
against the simdjson 4.6.11 C++ library at the pinned commit, and it was not
run.

## Identity

Source identity, verified from the pinned tree at capture time:

| field | value |
|---|---|
| repository | `https://github.com/scidonia/lean-llvm` |
| branch | `dag/json-perf` |
| commit | `89250da2e85080b0c4aaa4a8da87fc96863eea6c` |
| pinned tree | `llvm-json` (the extract basename recorded in `metadata.txt`) |
| tree archive sha256 | `64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc` |
| `SHA256SUMS` sha256 | `2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19` |
| `walk.zig` | `586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845` |
| `walk_matched.zig` | `0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5` |
| `c_helpers.c` | `8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394` |
| `tape_flat.c` | `e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016` |
| `tape_abi.c` | `409ce2b2ee0e351ca2ab01b30260ac8899cb93bbc6e9d439b6ddf7e73f0705a5` |
| `build.sh` | `1f0bdf118300ba283e6398102b2f9955646f9b76a6cdc239dae012ce1d19f5ba` |

Configuration identity:

| field | value |
|---|---|
| Zig | `/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig` |
| Zig version | `0.17.1` |
| target | `x86_64-linux-gnu` |
| CPU | `x86_64_v3+pclmul` |
| Fast walk flags | `build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json` |
| Safe walk flags | `build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseSafe -fPIC -fcompiler-rt -I kernel/json` |
| staging defines | `-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1` |
| C object flags | `-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json` |
| adapter flags | `-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden -I kernel/json -DTAPE_ABI_ZIG=1` |

Host and protocol:

| field | value |
|---|---|
| worker | `nixos` |
| uname | `Linux 6.18.64 x86_64` |
| CPU model | `AMD EPYC 9B45` |
| processors | `16` |
| host digest | `08c02b3c1b0449638f49898630c4d487acc645ccd35091d7258252ab1d8cb302` |
| capture | 5 rounds × 21 repetitions, CPU 0, one warm-up |
| corpus | 10 valid documents, 18 refusal documents |
| behavior | 188 differential documents, 0 divergences, `differential.sh` archive-tree skip `no-python3` |

Built identity, by sha256 from this run:

```
build.fast.archive_baseline_sha256 7305e5664bb28410a226b52ecded7cf4f371592278d6e0906bb3e5e468a8c9fd
build.safe.archive_baseline_sha256 7305e5664bb28410a226b52ecded7cf4f371592278d6e0906bb3e5e468a8c9fd
build.fast.archive_zig_sha256      9a9f96f5438fb939083193276bd4d58201f9d707e42e280bae2ac101f94a8525
build.safe.archive_zig_sha256      dfa626bc1bb7789d4fa6f933a592e60c2d6f9708fe08c915f1c102e15bb2dc78
build.fast.object.walk_fast.o      f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0
build.fast.object.c_helpers.o      0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5
build.fast.object.tape_flat_zig.o  f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620
build.fast.object.tape_abi_zig.o   835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966
build.fast.object.zig_entry.o      fd2c05307241b7a01cae67f02f9f031c29d424ea90f95beded6e5265966ed368
build.safe.object.walk_safe.o      db2aa8be4b9fb461dfcd35aed84c645ef919268275363ed4e6b671c58851b11f
build.safe.object.c_helpers.o      0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5
build.safe.object.tape_flat_zig.o  f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620
build.safe.object.tape_abi_zig.o   835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966
build.safe.object.zig_entry.o      951cb0fa7fa508c2f497614a1f6435affcb4513c65cf4d89b96b34653eee831d
```

`expected/metadata.txt` is the harness's own output, copied verbatim. Its first
line, `item T4`, is the harness's label for the capture protocol, not this
record's item title; the record's item is `benchmark.txt`'s release-benchmark
title.

The raw capture bundle is `perf/out/r7-2026-12-05` (repo-relative). It is
untracked capture output, not part of this record's tracked bytes.

## Results

`expected/summary.tsv` is the analysis of the recorded rows by
`perf/analyze.awk`. Every number in this section is a **harness walk-arm
ratio**: the `walk-zig` timed region over the `walk-flat` timed region, both
inside the same C stage-1 harness at the same staging defines and
`FLAT_VALIDATE=1`, with only the walk object differing. A walk-arm ratio above 1
means the `walk-zig` timed region is slower than the `walk-flat` timed region
for that document; `within` is 1 when the ratio is at most 1.10.

ReleaseFast:

| document | walk-arm ratio | within 1.10 |
|---|---:|---:|
| dense-1m.json | 1.062784 | 1 |
| escaped-1m.json | 0.999862 | 1 |
| escaped-32k.json | 0.988668 | 1 |
| config-16k.json | 0.974663 | 1 |
| log-64k.json | 0.959880 | 1 |
| nested-1m.json | 0.953463 | 1 |
| unicode-32k.json | 0.938510 | 1 |
| api-64k.json | 0.883459 | 1 |
| numeric-1m.json | 0.765840 | 1 |
| geo-64k.json | 0.742116 | 1 |

Aggregate: walk-arm median `0.956671`, worst `dense-1m.json` at `1.062784`, range
`0.320668`, every row within 1.10 (`within10_all=1`, exceptions `none`).
Dispersion of the row medians: maximum relative MAD `4782` ppm for `walk-zig`
and `9719` ppm for `walk-flat`; 5 rounds × 21 repetitions. Refusals: 18
documents, identical outcomes in both arms.

ReleaseSafe:

| document | walk-arm ratio | within 1.10 |
|---|---:|---:|
| dense-1m.json | 1.155046 | 0 |
| log-64k.json | 1.039636 | 1 |
| config-16k.json | 1.033827 | 1 |
| unicode-32k.json | 1.024383 | 1 |
| escaped-32k.json | 1.018687 | 1 |
| escaped-1m.json | 1.010196 | 1 |
| nested-1m.json | 1.005167 | 1 |
| api-64k.json | 0.965839 | 1 |
| numeric-1m.json | 0.760316 | 1 |
| geo-64k.json | 0.700307 | 1 |

Aggregate: walk-arm median `1.014441`, worst `dense-1m.json` at `1.155046`, range
`0.454739`, one row beyond 1.10 (`within10_all=0`, exceptions
`dense-1m.json`; the median is within: `within10_median=1`). Dispersion:
maximum relative MAD `7407` ppm for `walk-zig` and `10787` ppm for
`walk-flat`. Refusals: 18 documents, identical outcomes.

The aggregate is the median of the ten per-document walk-arm ratios, not a
whole-corpus ratio.

## Rates

These are harness walk-arm rates: each arm is the timed `walk-flat` or
`walk-zig` region inside the same C stage-1 harness, with only the walk object
differing. The rates are derived quotients of each recorded `ROW` row's
`median_ns`, `bytes`, and `count`, with `count` the harness's tape-word count:

```
doc_s   = 1 / (median_ns / 1e9)
mib_s   = (bytes / 1048576) / (median_ns / 1e9)
mword_s = (count / 1e6) / (median_ns / 1e9)      # tape words written
```

The per-arm aggregate is a corpus-sum quotient over the ten per-document
medians, not one measured run of all ten documents:

```
doc_s   = 10 / (sum_median_ns / 1e9)
mib_s   = (sum_bytes / 1048576) / (sum_median_ns / 1e9)
mword_s = (sum_count / 1e6) / (sum_median_ns / 1e9)
```

The two arms carry the same `bytes`, `count`, and `status` for each document
(the harness's equality gate), so a rate difference is a time difference, not a
different output.

ReleaseFast (`expected/rates-fast.tsv`):

| document | flat docs/s | flat MiB/s | flat Mword/s | zig docs/s | zig MiB/s | zig Mword/s |
|---|---:|---:|---:|---:|---:|---:|
| api-64k.json | 27690.092485 | 1730.630780 | 497.203301 | 31310.664412 | 1956.916526 | 562.214290 |
| config-16k.json | 115167.568813 | 1799.493263 | 562.248071 | 118161.408484 | 1846.272008 | 576.863996 |
| escaped-32k.json | 66742.307949 | 2085.697123 | 207.501835 | 67467.278370 | 2108.352449 | 209.755768 |
| geo-64k.json | 9083.889722 | 567.743108 | 187.664078 | 12230.620582 | 764.413786 | 252.672391 |
| log-64k.json | 38896.884360 | 2431.055272 | 514.411296 | 40521.922360 | 2532.620147 | 535.902423 |
| unicode-32k.json | 57917.294104 | 1809.915441 | 403.162284 | 61713.157245 | 1928.536164 | 429.585288 |
| dense-1m.json | 1256.084158 | 1256.084158 | 573.365992 | 1182.244112 | 1182.244112 | 539.660152 |
| escaped-1m.json | 1143.756462 | 1143.756462 | 112.057252 | 1143.638738 | 1143.638738 | 112.045718 |
| nested-1m.json | 705.299195 | 705.299195 | 739.471646 | 739.875908 | 739.875908 | 775.723636 |
| numeric-1m.json | 663.533902 | 663.533902 | 155.272905 | 867.453158 | 867.453158 | 202.991846 |
| **aggregate** | **2079.781673** | **887.156870** | **395.927205** | **2271.438747** | **968.910591** | **432.412886** |

ReleaseSafe (`expected/rates-safe.tsv`):

| document | flat docs/s | flat MiB/s | flat Mword/s | zig docs/s | zig MiB/s | zig Mword/s |
|---|---:|---:|---:|---:|---:|---:|
| api-64k.json | 27968.898585 | 1748.056162 | 502.209543 | 28993.070656 | 1812.066916 | 520.599577 |
| config-16k.json | 115834.588208 | 1809.915441 | 565.504460 | 111806.797853 | 1746.981216 | 545.840787 |
| escaped-32k.json | 66791.343842 | 2087.229495 | 207.654288 | 65517.919151 | 2047.434973 | 203.695211 |
| geo-64k.json | 9049.282392 | 565.580149 | 186.949125 | 12880.622392 | 805.038899 | 266.100778 |
| log-64k.json | 38836.459668 | 2427.278729 | 513.612179 | 37355.248412 | 2334.703026 | 494.023160 |
| unicode-32k.json | 57917.294104 | 1809.915441 | 403.162284 | 56538.700741 | 1766.834398 | 393.565896 |
| dense-1m.json | 1255.674077 | 1255.674077 | 573.178802 | 1086.518371 | 1086.518371 | 495.964128 |
| escaped-1m.json | 1135.923466 | 1135.923466 | 111.289830 | 1122.237472 | 1122.237472 | 109.948972 |
| nested-1m.json | 706.576960 | 706.576960 | 740.811320 | 702.782174 | 702.782174 | 736.832673 |
| numeric-1m.json | 663.772177 | 663.772177 | 155.328663 | 874.158731 | 874.158731 | 204.561011 |
| **aggregate** | **2078.388069** | **886.562411** | **395.661905** | **2193.409594** | **935.626280** | **417.558507** |

## Historical context

`expected/historical.tsv` carries these figures with their status and
provenance. Every row is `historical-not-reproduced`; none is a result of this
run.

| figure | value | source |
|---|---|---|
| T4 fast median / worst | `0.960415` / `1.114931` | `perf/expected/summary.tsv:2,12`; `perf/README.md:125` |
| T4 safe median / worst | `1.050195` / `1.148362` | `perf/expected/summary.tsv:16,26`; `perf/README.md:144` |
| T4 host and date | digest `4259977f…`, `2026-12-04` | `perf/README.md:3-6` |
| earlier matched medians | `0.963632` / `1.046668` | `docs/planning/zigolean-json-performance-decision.md:117` |
| intermediate J6 medians | `0.964474` / `1.068547` | `docs/planning/zigolean-json-performance-decision.md:93-95` |
| final nested / parity | `0.854687`, `1.023223`, `0.737735`, `0.754142` | `docs/planning/zigolean-json-performance-decision.md:116-118` |
| producer vs simdjson 5.0.5, held-out six | `0.910` | pinned tree `docs/json-competitor-remeasure.md` at `89250da` (base `f01a4a0`) |
| producer vs yyjson 0.13.0, held-out six | `0.895` | pinned tree `docs/json-competitor-remeasure.md` at `89250da` (base `f01a4a0`) |
| producer vs simdjson, four shapes | `0.718` | pinned tree `docs/json-competitor-remeasure.md` at `89250da` (base `f01a4a0`) |
| producer vs yyjson, four shapes | `0.828` | pinned tree `docs/json-competitor-remeasure.md` at `89250da` (base `f01a4a0`) |
| per-shape losses | `1.279` (dense vs yyjson), `1.105` (unicode vs simdjson) | pinned tree `docs/json-competitor-remeasure.md` at `89250da` (base `f01a4a0`) |
| superseded cross-library table | held-out `0.937` / `0.925`; shapes `0.879` / `1.015` | pinned tree `docs/json-cross-library-result.md` at `89250da` (base `fe46400`) |
| comparator builds | simdjson `5.0.5` (clang++ `21.1.8`, `digest-bench 6d385eb4…`, `icelake`); yyjson `0.13.0` (clang `21.1.8` LTO, `yyjson-arm 1a0fde61…`, tarball `34e0f62a…`) | pinned tree `docs/json-cross-library-result.md` at `89250da` (base `fe46400`) |
| producer build (historical) | clang `21.1.8` + Lean `4.35.0`; pair `5f515f88…`; archive `a70d5f01…` | pinned tree `docs/json-cross-library-result.md` at `89250da` (base `fe46400`) |
| in-tree comparator road | simdjson `4.6.11`, C pipeline | pinned tree `kernel/json/bench/paired.sh` at `89250da` (not run) |

The pinned tree at commit `89250da2e85080b0c4aaa4a8da87fc96863eea6c` records
these figures; Zigolean does not vendor `docs/json-competitor-remeasure.md` or
`docs/json-cross-library-result.md`. The remeasure page (base `f01a4a0`, fresh
worker `remeasure-01a21253`, 30 November 2026, corpus manifest `890bda80…`)
supersedes the cross-library table (base `fe46400`, host EPYC 9B45 with 8
vCPUs, 30 November 2026) for current-tree claims. The remeasure figures are the
median of two six-round sessions of the Lean-LLVM producer (validate-only, fast
fold) against each comparator. The cross-library table's comparator and
producer builds are recorded with clang 21.1.8 and Lean 4.35.0 as printed
above. Those actors and hosts are not this run's: the competitor figures
compare the Lean-LLVM producer, not the Zig walk, on an 8-vCPU EPYC 9B45
(cross-library) or the `remeasure-01a21253` worker (remeasure), not this run's
16-vCPU host. The corpus manifest hash is the one this run also measures, so
the document set is shared while the actor, host size, and session are not. All
hashes are recorded as the pages print them, truncated with `…`; the record
does not expand them.

The decision recorded for this item is to run no fresh competitor comparison.
The absence of a Zig-entry comparator harness or competitor build scripts and
binaries in the tree rules out a fresh comparison. A fresh
C-pipeline versus simdjson 4.6.11 run (`paired.sh --unit reference`) was
declined because it would not compare the Zig build and would add a second
lane. No Zig-versus-competitor result is claimed.

## Within-10% judgment

For this run only: the ReleaseFast harness walk-arm median is `0.956671` and
every one of its ten per-document walk-arm ratios is within 1.10. The
ReleaseSafe harness walk-arm median is `1.014441`, within 1.10, but one
per-document walk-arm ratio, `dense-1m.json` at `1.155046`, is beyond it. No
comparison against the historical T4 figures is offered as a paired change,
because the host differs.

## Reproducibility and limits

`bash Zigolean/ReleaseFast/Benchmark/checks/verify.sh` proves the record's
identity (source, pin, configuration, host digest, corpus) and
that `expected/summary.tsv` and both rate tables are the documented functions of
the recorded `timings-*.tsv` rows. It also re-runs its own mutation matrix and
requires each named mutation to be refused. It cannot recompute the built object
hashes, re-measure the nanosecond values, or prove from text that the recorded
ratios were physically measured; the raw capture bundle is the evidence for
those layers. The ratio field and the `median_ns` values themselves are inputs
to the recorded rows, not derived by the check.

To re-run the capture and the check, with the pinned tree at the pin's default
path (or `LEAN_LLVM_SRC` exported), the pinned Zig and C toolchain on `PATH`,
and a quiet host:

```bash
export PIN_ARCHIVE_SHA256=$(awk '$1=="source.archive.sha256"{print $2}' perf/expected/metadata.txt)
bash Zigolean/ReleaseFast/Benchmark/run.sh --preflight
bash Zigolean/ReleaseFast/Benchmark/run.sh --out perf/out/r7-2026-12-05
bash Zigolean/ReleaseFast/Benchmark/checks/verify.sh
```

The wrapper refuses to start when `load1` is above 1.00 or a build process is
running, and the harness's own `ROUND` rows must show `load1 <= 1.00` and
`steal_ticks = 0`. The capture line writes the untracked bundle named above; if
that bundle is still present, choose a new `--out` name, because the wrapper
refuses to overwrite an existing capture. `perf/run.sh` refuses any output root
outside `perf/out/`.

## Files

| path | role |
|---|---|
| `RECORD.md` | this record |
| `run.sh` | quiet gate, capture wrapper, rate derivation, candidate-artifact assembly |
| `rate.awk` | rate derivation over the filtered timing rows |
| `checks/verify.sh` | repository-only identity and derivation checks, with the mutation matrix |
| `expected/metadata.txt` | the harness's identity output, copied |
| `expected/benchmark.txt` | item, lane, variants, rate formula, raw bundle path |
| `expected/summary.tsv` | this run's ratio summary |
| `expected/timings-fast.tsv` | this run's filtered fast rows |
| `expected/timings-safe.tsv` | this run's filtered safe rows |
| `expected/rates-fast.tsv` | derived fast rates |
| `expected/rates-safe.tsv` | derived safe rates |
| `expected/manifest.tsv` | the measured corpus manifest |
| `expected/refusals.tsv` | the measured refusal table |
| `expected/historical.tsv` | historical figures with provenance and status |
| `expected/quiescence.txt` | the pre-run quiet gate and its verdict |
| `expected/sources.sha256` | the frozen producer scripts |
| `expected/raw-bundle.sha256` | the raw capture bundle listing |
