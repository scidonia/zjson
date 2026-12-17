# ReleaseFast public-entry differential record

This record covers the ReleaseFast public native entry
`LeanLLVM.JSON.parseBytesNativeTape` executed through a repository-built
`lean_exe` against the tracked differential corpus, at per-case limits. It is
executable evidence on one lane and one pinned source; it is not a theorem and
does not prove `publicTarget`.

Related records:

- `RECORD.md` — the C public entry (`leanllvm_json_tape_flat`) and the model
  differential over `cases.tsv`. That record's "Public Lean entry gap" section
  describes its own base revision; the gap it names is closed here.
- `expected-public/` — the exact observation stream, metadata, controls,
  coverage and their hashes.
- `Public/Delivery.lean` — the delivery record now omits the
  `noExecutableBuild` and `noPublicEntryDifferential` non-claims; the remaining
  non-claims are unchanged.

## Status

The executables were built, and the differential ran through the public Lean
entry over all 45 rows of `public-cases.tsv`: 45 rows agree, the four staging
rows are ordinary exact refusals through the entry, the depth rows use the 520
clamp, the limit row returns `inputTooLong`, and both fallback lanes are
exercised. Ten mutating comparator controls fail for their named field, the no-op
control passes, and the synthetic producer control reports the fake header's
`producerRefusal`. `checks/verify-public.sh` reproduces the tracked record byte
for byte and re-runs every control.

## Identity

All hashes are sha256. The paths below are relative to the repository root.

| artifact | sha256 |
| --- | --- |
| archive, Zig adapter (`libnative_tape_zig.a`) | `16ac36bed290e61c029407756f21688d00ea9cf7fcfba318aa90e9612a1067a3` |
| archive, baseline (`libnative_tape_baseline.a`) | `7f4fb026e12d56f3f6b59eceace8e02154ae53016472ddbaf1c2cfaf84f1ae09` |
| `walk_fast.o` (Zig `ReleaseFast`) | `3c94654505f97955a9a7869539e804e3e12459bf24c1ff14a638f4d4add4ea76` |
| `tape_flat_zig.o` | `f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620` |
| `tape_abi_zig.o` (`TAPE_ABI_ZIG=1`) | `835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966` |
| `c_helpers.o` | `0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5` |
| `tape_flat.o` (baseline) | `be9f95e53c5396b06e5211e5e94fd5eea9f819d9f151fc4780429dc9c72a00a0` |
| `tape_native.o` (committed fallback) | `854dbbf37873c985537bd67d660b876c50f3cf244a672355b3b5560047f106a9` |
| release executable `zigolean-releasefast-entry-check` | `7c1ac599060422c81d804f4bd503630e045fcba02ae1844c401590411817306b` |
| producer control `zigolean-releasefast-entry-producer-control` | `58cf25ffcdb114a9596f2752c857d79f4d04b715fc9159bd8545b1723f317d3d` |
| observation stream `public.obs` | `1200f77f75bbe1405d0276d094c4b11f0e374f62f4df5006f7b80f16d245d59c` |
| metadata `metadata.txt` | `576260e8ac29b1e60525e5cd74f8ec09a9912bd2f14e80c98c38644a986983c8` |

The baseline archive's 13 members are
`s1_block.o entry.o escape.o utf8.o tape_native.o tape_flat.o
tape_flat_delivery.o tape_flat_walk_nopol.o tape_flat_walk_pol.o
tape_flat_walk_empty.o tape_flat_walk_delivery_nopol.o
tape_flat_walk_delivery_pol.o tape_abi.o`. The Zig archive keeps those members
except `tape_abi.o` and adds `tape_abi_zig.o tape_flat_zig.o c_helpers.o
walk_fast.o`, for 16 members. `expected-public/metadata.txt` records both
member lists, all 17 object hashes (the 13 baseline members and the 4
added Zig objects) and the exact command lines.

The repository declares two additive `[[lean_exe]]` targets in
`lakefile.toml`:

- `zigolean-releasefast-entry-check`, root
  `Zigolean.ReleaseFast.Differential.PublicEntryRunner`, linking
  `.lake/build/releasefast-public/libnative_tape_zig.a`;
- `zigolean-releasefast-entry-producer-control`, root
  `Zigolean.ReleaseFast.Differential.PublicEntryProducerControl`, linking
  `.lake/build/releasefast-public-control/fake_producer.o`.

No dependency, manifest, library glob or default target changed.

## Configuration

Recorded in `expected-public/metadata.txt`:

- Lean `4.35.0` and Lake `5.0.0-src` from the pinned store; `leanc` with the
  pinned C compiler (`gcc` 16.2.0).
- Zig `0.17.1`, target `x86_64-linux-gnu`, CPU `x86_64_v3+pclmul`,
  `-O ReleaseFast`.
- The staged C flags and defines, the adapter's `-DTAPE_ABI_ZIG=1`, the Zig
  walk's `build-obj` command, the baseline and Zig archive commands, and the
  `--gc-sections`-aware final executable link through Lake.
- Pinned kernel source identity: `source-verification/SHA256SUMS` verifies 13
  `kernel/json` rows of the 89250da tree at `/tmp/pinned-kernel`; the manifest
  and every compiled unit's hash are in the metadata.

## Corpus and limits

`public-cases.tsv` has 45 data rows: the 42 rows of the untouched `cases.tsv`
plus three override rows that reuse existing fixtures under their own names.
`cases.tsv`, every corpus file and `expected/` are byte-unchanged.

- Ordinary rows: `maxInput = n`, `maxDepth = min(requested, 520)`,
  `maxTokens = if n = 0 then 1 else n`.
- `limit-input-too-long`: `{}` with `maxInput = 1` → `inputTooLong`.
- `fallback-capacity-refuse`: `{}` with `maxTokens = 1` → `outOfCapacity`.
- `fallback-capacity-accept`: `whitespace` with `maxTokens = 7` (n = 8) → `ok`.
- The same bytes at ordinary limits are the paired controls (`empty-object`,
  `whitespace`).
- Depth: `depth-128-accept`/`depth-129-refuse` at 128, and
  `depth-520-accept`/`depth-521-refuse` at the requested 600 clamped to 520.

The 520 clamp is required because the pinned walks cap depth at
`min(max_depth, 520)`, while `parseBytes` uses `maxDepth` directly. These rows
are observations at those limits; they are not instances of `publicTargetAt`,
which is quantified at `Limits.default`.

## Results

`public.obs` is one tab-separated row per case. Each row carries the source
case, coverage tag, declared outcome, limits, fixture byte length and sha256;
the reference and public status/error/count/size/token list/word list; the
agreement class; and the first differing field. On success the reference words
are computed independently from the reference token list with `packedTokens`,
the buffer words are read with `readWord`, and the buffer is decoded with
`recordToken`; the row also records `16 + 8 * count` extents. On a refusal the
row carries the exact `ParseError` in a canonical text form (constructor, reason,
payload, offset).

Summary: **45 rows agree, 0 divergences.**

| outcome | rows |
| --- | --- |
| `ok` | 17 |
| `invalid` | 24 |
| `inputTooLong` | 1 |
| `depthExceeded` | 2 |
| `outOfCapacity` | 1 |

Coverage tags (named rows are in `expected-public/coverage.txt`):

| tag | rows |
| --- | --- |
| `plain` | 21 |
| `policy` | 13 |
| `staging` | 4 |
| `depth` | 4 |
| `limit` | 1 |
| `fallback` | 2 |

The policy tag covers every `raw-noncharacter-*` row, every `utf8-anyhi-*` row
and `refuse-pol-trailing`. The four staging rows are ordinary refusals through
the public entry: the producer's staging refuses, and the entry replays
`parseBytes`, so the recorded public error is the reference's (for example
`invalid:byteOrderMark` and `invalid:badUTF8:1`). The producer's own diagnostic
word is not exposed by this entry on those rows; `RECORD.md` covers the C
entry's own pair.

## Fallback evidence

**Capacity fallback.** `tape_flat.c` delegates to the committed producer
`leanllvm_json_tape` when `cap < n || max_tokens < n`; the adapter always passes
`cap = n`, so `max_tokens < n` triggers it. Static selection:
`nm -u tape_flat_zig.o` names `leanllvm_json_tape`, and `objdump -r` shows the
relocation to it. Behavioural selection: `fallback-capacity-refuse` (maxTokens
1 < n 2) returns `outOfCapacity` from both entries, and
`fallback-capacity-accept` (maxTokens 7 < n 8) returns the same two-token tape
as the reference. The paired no-delegation controls `empty-object` and
`whitespace` also agree.

**Decode fallback (`producerRefusal`).** Reachable only when the producer
refuses while the reference accepts. The synthetic control executable links a
fake `leanllvm_json_tape_native` that returns the header
`status 1 / reason 3 / offset 0 / found 0 / lit 2`; the reference accepts `{}`,
so the entry must return
`invalid:badLiteral:0:66616c7365` (= `.invalid (.badLiteral 0 (literal "false"))`).
The control row records exactly that, while the release executable on the same
bytes is `ok` at two tokens. The control is labelled `control` in
`expected-public/controls.txt` and is excluded from the agreement summary.

The adapter's call target is a compile-time choice: `tape_abi_zig.o` is compiled
with `-DTAPE_ABI_ZIG=1` and its relocation is to
`leanllvm_json_tape_flat_zig`; there is no `getenv` or runtime producer choice.
The only runtime branch in the producer path is the capacity fallback above.

## Link selection observations

`expected-public/metadata.txt` records `ar t` for both archives, `nm -u` and
`objdump -r` for the adapter and staging objects, and `nm`/`readelf -d` for the
executable. On this lane:

- the executable defines `leanllvm_json_tape_flat_zig`, the three
  `leanllvm_json_zig_walk_*` exports, the committed `leanllvm_json_tape` and the
  referenced `llzig_*` helpers;
- `tape_abi_zig.o` defines `leanllvm_json_tape_native` and
  `leanllvm_json_tape_native_delivery` as global `T`; in the extracted
  executable `leanllvm_json_tape_native` is local `t` and
  `leanllvm_json_tape_native_delivery` is absent. The delivery entry is not
  referenced by `parseBytesNativeTape`;
- `llzig_string_body` and `llzig_source_offset` are defined in `c_helpers.o`
  but are not extracted into the image, because the Zig walk does not reference
  them and the link uses `--gc-sections`. The archive and object still define
  all five helper symbols;
- `tape_flat.o`, `tape_flat_delivery.o` and the delivery walks remain in the
  archive but are not extracted (unreferenced by this entry).

These are observations of the extracted image, not claims that every archive
member is linked.

## Reproduction

Provision the pinned kernel tree first. The scripts compile from
`LEAN_LLVM_SRC` (default `/tmp/pinned-kernel` on this lane), the extracted
89250da tree whose `kernel/json` rows `source-verification/SHA256SUMS` pins;
`source-verification/pin.env`'s `LEAN_LLVM_SRC_DEFAULT` is `/tmp/llvm-json`,
which this lane does not carry. With the pinned Lean, Zig and binutils store
paths and `LEAN_CC` on `PATH`, from the repository root:

```bash
export LEAN_LLVM_SRC=/tmp/pinned-kernel
bash Zigolean/ReleaseFast/Differential/public-build.sh
PUBLIC_PUBLISH=1 bash Zigolean/ReleaseFast/Differential/public-run.sh
bash Zigolean/ReleaseFast/Differential/checks/verify-public.sh
```

`public-build.sh` verifies the pinned kernel manifest, builds the baseline and
Zig archives, builds both executables and writes `metadata.txt`.
`public-run.sh` verifies the corpus bytes and hashes, runs the differential and
the producer control, runs `public-compare.sh` and its controls, writes the
coverage file and the observation hashes, and (only after the comparator
accepts the stream) publishes `expected-public/`. `verify-public.sh` rebuilds,
re-runs, byte-compares the tracked record, checks the archive membership and
link selection, reruns every control, and inspects the Delivery axiom census.

## Recorded deviations and lane observations

- **Toolchain activation.** The plan's `nix develop --offline` does not build
  on this worker (it attempts to build a toolchain). The builds ran from the
  already-verified pinned store paths instead: Lean `4.35.0`, Zig `0.17.1`,
  binutils `2.46`, and the `gcc` wrapper as `LEAN_CC`. Every command and version
  is recorded in `expected-public/metadata.txt`.
- **Baseline object flags.** The baseline `tape_flat.o` is compiled with the
  pinned recipe's staging defines plus `-DFLAT_EMIT_POS8=0` (the per-block
  `FLAT_EMIT_AUTO=1` takes precedence). The exact command is recorded.
- **Store-path observation.** The Lean store path on this lane is
  `/nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4.35.0`, and the adapter
  include directory is that path's `include`. The frozen R1 literal names a
  different Lean store path (`y4gc…`). This is a lane observation, not an
  equality claim about the frozen record.
- **R7 hashes.** The recorded `tape_abi_zig.o`, `tape_flat_zig.o` and
  `c_helpers.o` hashes agree with the R7 literals on this lane; the
  `walk_fast.o` and archive hashes differ. These are build observations under
  this compiler/target/flags, not a cross-environment identity claim.
- **Executable roots.** Lake accepted the library-module roots
  (`Zigolean.ReleaseFast.Differential.PublicEntryRunner` and
  `…PublicEntryProducerControl`) directly; no `srcDir` fallback was needed.

## Not exercised

- `producerRefusal` statuses 2, 3 and 4 through the public entry: only the
  status→constructor mapping is guarded in `Public/Checks.lean`; the synthetic
  control exercises status 1.
- The producer's input bound `n > 2^30 - 1`: no corpus row reaches it.
- Allocation failure / the `noMemory` panic.
- The `_native_delivery` entry and the delivery-walk objects: present in the
  archive, never called by `parseBytesNativeTape`.
- Unreferenced archive members versus the extracted image (listed above).
- Concurrency and re-entrancy of the entry.
- Cross-environment object identity: the hashes are build observations, not an
  equality claim between environments.
- `publicTarget` remains stated, not proved; this record is executable
  agreement evidence on the tracked corpus at the recorded limits.

## Known stale claims outside this lane's owned paths

`Public/Target.lean:62-63` and `Public/FREEZE.md:175-176` still state that the
entry is not executable in Lean; `Release/RELEASE.md:205,334` and
`docs/planning/zigolean-current-handoff.md:56` still say the V1 differential is not done.
Those files are outside this lane's owned paths and were not edited. They are
recorded here as known stale statements for the item that owns those surfaces.
