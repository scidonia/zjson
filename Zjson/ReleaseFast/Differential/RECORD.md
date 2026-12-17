# ReleaseFast semantic-fidelity differential

This directory is an executable differential between the pinned ReleaseFast
producer and the Lean model of its stage-2 walk. One process stages each
tracked document with `kernel/json/tape_flat.c` compiled under the scored
staging defines, captures the staged entry stream and escape list at the
`FLAT_DUMP_IR` hook, calls the shipped public entry, then calls the recorded
arm's stock-Zig export (`kernel/json/zig/walk_matched.zig`) directly with the
same staged input. The Lean side consumes the captured staged input, runs
`ModelFull.walkFull` with `policyFold` composed over its tape, and compares its
own `Stage1.entryArray` with the capture. The two observation streams are
compared by `compare.sh` under the layered rules below.

The differential makes no proof claim. It records executable observations on a
fixed corpus, one compiler, one target and one set of caller parameters.

## Pinned source and build

| field | value |
| --- | --- |
| source commit | `89250da2e85080b0c4aaa4a8da87fc96863eea6c` (`dag/json-perf`) |
| source root | `$LEAN_LLVM_SRC` (the R1 archive extracted; `/tmp/llvm-json` on the recorded lane) |
| manifest | `source-verification/SHA256SUMS`, sha256 `2ce7108d…`, 13 `kernel/json` rows verified |
| R1 `SourcePin` | `walk.zig` `586c1711…`, `walk_matched.zig` `0f1b2283…`, `tape_flat.c` `e7a30db0…`, `tape_abi.c` `409ce2b2…`, `c_helpers.c` `8a347464…`, `build.sh` `1f0bdf11…`; all verified |
| R1 archive | recorded sha256 `64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc`; checked when the archive is present (`LEANLLVM_ARCHIVE`), absent on the recorded lane |
| Zig | 0.17.1, `x86_64-linux-gnu`, `x86_64_v3+pclmul`, `ReleaseFast` |
| C compiler | `leanc` (gcc 16.2.0) on the recorded lane; `clang`, else `leanc`, else `<zig> cc` |
| Lean | 4.35.0 |

The stock walk object is built with exactly:

```text
$ZIG build-obj $LEAN_LLVM_SRC/kernel/json/zig/walk_matched.zig \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt -I $LEAN_LLVM_SRC/kernel/json \
  -femit-bin=$R6_OUT/walk_matched.o
```

Its sha256 is recorded as a build observation only. The ELF object hash is not
reproducible across build environments, so the record makes no equality claim
with the R1 `scoredBuild.walkObjectSha` (`7e10abcf…`). Source identity is the
pinned commit, the manifest and the R1 per-file hashes.

The native executable is compiled with
`-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64
-falign-functions=64 -I $LEAN_LLVM_SRC/kernel/json` from `Driver.c`,
`tape_flat.c` (with `FLAT_DUMP_IR`, the scored staging defines and the
`record_walk_*` dispatch names), `entry.c`, `escape.c`, `utf8.c`,
`s1_block.c`, `tape_native.c` and `zig/c_helpers.c`, and linked with
`-Wl,--no-undefined`. The exact command lines are in `expected/metadata.txt`.

### Lane prerequisites

Outside the repository: the pinned Zig is realised with
`nix-store --realise /nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1`,
and `$LEAN_LLVM_SRC` (default `/tmp/llvm-json`) is the extracted R1 archive.
`run.sh` exits with a named diagnostic naming whichever is missing. The prep
tarball `/tmp/leanllvm-pin-git.tgz` carries no `kernel/json/zig` files and is
not used.

## Corpus, entry/mode matrix and observed outcomes

`cases.tsv` records each case's path, class, requested depth, byte length and
sha256. The runner and the driver both verify length and sha256 before any call.
The arm is the observed dispatch (empty iff `nxp = 0` and `any_hi = 0`; else pol
iff `any_hi`; else nopol); `n/nep/nxp` are the staged document length, real
entry count and escape-list count; `cfg` and the runtime policy are the intended
walk configuration recorded for the arm. `walkFull` itself ignores `cfg`;
`policyFold` reads it, and the staged `any_hi`, to select the compiled policy
arm.

| case | class | depth | bytes | sha256 | arm | n/nep/nxp | any_hi | export | public outcome |
| --- | --- | ---: | ---: | --- | --- | --- | ---: | --- | --- |
| `empty-object` | accept | 128 | 2 | `44136fa355b3678a1146ad16f7e8649e94fb4fc21fe77e8310c060f61caaff8a` | empty | 2/2/0 | 0 | `leanllvm_json_zig_walk_empty` | ok/none/0 |
| `empty-array` | accept | 128 | 2 | `4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945` | empty | 2/2/0 | 0 | `leanllvm_json_zig_walk_empty` | ok/none/0 |
| `scalars` | accept | 128 | 49 | `1e92609a770f18b0b2cc0669a8852356acee8554a5f1e764517d0fb413402100` | empty | 49/15/0 | 0 | `leanllvm_json_zig_walk_empty` | ok/none/0 |
| `utf8-plain` | accept | 128 | 28 | `b477dd55269f6059471f3d570e9ebd6f477f89a8856b22e975a0c736820a8f85` | empty | 28/10/0 | 0 | `leanllvm_json_zig_walk_empty` | ok/none/0 |
| `whitespace` | accept | 128 | 8 | `7c0cf4a6aff94883f941bae44f6b8b1d8cb620c187f8ee8ec0d2bfdc62a271cf` | empty | 8/2/0 | 0 | `leanllvm_json_zig_walk_empty` | ok/none/0 |
| `escape-simple` | accept | 128 | 28 | `26a4032298c27933214a677ddbd035bdf0ebb897192f2e7afe09a385ef5b3069` | nopol | 28/4/8 | 0 | `leanllvm_json_zig_walk_val_nopol` | ok/none/0 |
| `escape-unicode-bmp` | accept | 128 | 22 | `cac24b46db0ac5b23342003a8e2d110f5841adcf96cebdf5614ff39a548c5d88` | nopol | 22/4/3 | 0 | `leanllvm_json_zig_walk_val_nopol` | ok/none/0 |
| `escape-paired-surrogate` | accept | 128 | 16 | `3db8b417350b78250d777491b3ec18cbdecc247757ff7af48429e43712a0cf66` | nopol | 16/4/2 | 0 | `leanllvm_json_zig_walk_val_nopol` | ok/none/0 |
| `escape-in-key` | accept | 128 | 15 | `41e4382e0a2c44b3d120a6209e47ba485fce3c2c40d2c4f527ccaa2bb9f48fe4` | nopol | 15/6/2 | 0 | `leanllvm_json_zig_walk_val_nopol` | ok/none/0 |
| `escaped-control` | accept | 128 | 16 | `10506ab425c038d5aa3e5ce146bbb381318f8af9db64eba830affe825c587e37` | nopol | 16/4/2 | 0 | `leanllvm_json_zig_walk_val_nopol` | ok/none/0 |
| `utf8-anyhi-div` | accept | 128 | 6 | `bd2916d74ec344bf95f57fef8aed2b61f36bc2cef42bdb61ad86bfe2cf5ee237` | pol | 6/4/0 | 1 | `leanllvm_json_zig_walk_val_pol` | ok/none/0 |
| `utf8-anyhi-yuml` | accept | 128 | 6 | `14eb83b4a016d4e31926cf8760b7e5210d969927891f8195306ee0499d59abb2` | pol | 6/4/0 | 1 | `leanllvm_json_zig_walk_val_pol` | ok/none/0 |
| `utf8-anyhi-mixed` | accept | 128 | 22 | `9346d3c7d7d5210c572b9ac4f09a682a80656eee46da95f56ccea99c70fd6141` | pol | 22/16/0 | 1 | `leanllvm_json_zig_walk_val_pol` | ok/none/0 |
| `refuse-empty-doc` | reject | 128 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | empty | 0/0/0 | 0 | `leanllvm_json_zig_walk_empty` | invalid/unexpectedByte/0 |
| `refuse-badtoken` | reject | 128 | 4 | `886ad6246ed150b2930495926ba07d579307bc7fecaf4b391650dca8bae7bc66` | empty | 4/4/0 | 0 | `leanllvm_json_zig_walk_empty` | invalid/unexpectedByte/3 |
| `refuse-colon` | reject | 128 | 7 | `767ee938616b3ef0c272d90d58a86d091f76789ba877e30c18514a88a5fdb752` | empty | 7/5/0 | 0 | `leanllvm_json_zig_walk_empty` | invalid/expectedColon/5 |
| `refuse-trailing` | reject | 128 | 3 | `f71998fe363b9c29116c80b5eecf33a2fedca3b6159724384485804b71651029` | empty | 3/2/0 | 0 | `leanllvm_json_zig_walk_empty` | invalid/trailingData/2 |
| `refuse-unterminated` | reject | 128 | 5 | `1624425d593955ba2e13664af2702d74fd6833f8f96bc7d0ba2cb76510aa8de7` | nopol | 5/2/59 | 0 | `leanllvm_json_zig_walk_val_nopol` | invalid/unexpectedEnd/1 |
| `refuse-number` | reject | 128 | 4 | `8e955b12c5bd485a2f5ad9ec07f09bf0cd19d368b6fed043e8049f6dc17cc899` | empty | 4/3/0 | 0 | `leanllvm_json_zig_walk_empty` | invalid/badNumber/2 |
| `refuse-escape` | reject | 128 | 6 | `adb65ea37d8b164632616cbc9c0c821d50b45b5550088741c6833a3055dfb528` | nopol | 6/4/1 | 0 | `leanllvm_json_zig_walk_val_nopol` | invalid/badEscape/2 |
| `refuse-unpaired-high` | reject | 128 | 10 | `aa59cd62acb952631f6dadcbdafd4d5dd85451ef5f51d5fe9e7246787edbb870` | nopol | 10/4/1 | 0 | `leanllvm_json_zig_walk_val_nopol` | invalid/unpairedSurrogate/2 |
| `refuse-unpaired-low` | reject | 128 | 10 | `05dbe0ec48f5dfeda8a21f7b9881165ea194d8a0a5161434850e04e8c7d8f170` | nopol | 10/4/1 | 0 | `leanllvm_json_zig_walk_val_nopol` | invalid/unpairedSurrogate/2 |
| `refuse-escaped-noncharacter` | reject | 128 | 10 | `093f3d1b0f5c40df1427a3bbb8e1999df3e923f475b0a9655c1a7eafbf69ebe3` | nopol | 10/4/1 | 0 | `leanllvm_json_zig_walk_val_nopol` | invalid/noncharacter/2 |
| `refuse-control-raw` | reject | 128 | 7 | `93b0119ff338b3ef451d6524be0804ff4effadeb82125859140adc6f87dfd6e8` | nopol | 7/4/1 | 0 | `leanllvm_json_zig_walk_val_nopol` | invalid/controlCharacter/3 |
| `refuse-pol-trailing` | reject | 128 | 7 | `ac1a55bdf0babde341e80aab3b2ebf9bab71bc9c7943020975c22db7de47d8b9` | pol | 7/5/0 | 1 | `leanllvm_json_zig_walk_val_pol` | invalid/unexpectedByte/6 |
| `raw-noncharacter-syntax` | reject | 128 | 5 | `46364515bc28926612af2b0d1f373eb2a136d2fee9fdb72506e3725a5688f6ef` | pol | 5/3/0 | 1 | `leanllvm_json_zig_walk_val_pol` | invalid/unexpectedByte/1 |
| `depth-128-accept` | accept | 128 | 257 | `a87f12d34d179c4dd058f06d205b96585bd84797eab5360fe32bc414d56028ba` | empty | 257/257/0 | 0 | `leanllvm_json_zig_walk_empty` | ok/none/0 |
| `depth-129-refuse` | limit | 128 | 259 | `e1b6a767efda695ed26993a0a7ddd323c19c0cc20f97685ee2a8e203e531f766` | empty | 259/259/0 | 0 | `leanllvm_json_zig_walk_empty` | depthExceeded/none/128 |
| `depth-520-accept` | accept | 600 | 1041 | `d7e8845fe2d61ec4d4b18c0971d38e5b22cb4a0806d028a0fea63c172c2ddd46` | empty | 1041/1041/0 | 0 | `leanllvm_json_zig_walk_empty` | ok/none/0 |
| `depth-521-refuse` | limit | 600 | 1043 | `58c663518ef85db5b6c7874d6d1d836f30c5ead383413d1330102962e8f17d39` | empty | 1043/1043/0 | 0 | `leanllvm_json_zig_walk_empty` | depthExceeded/none/520 |
| `stage-bom` | stage | 128 | 5 | `aa25e978046d680ef8740d837e6de5bc1e2a2dc6089dbda1012544b538d53f65` | none | 5/0/0 | 0 | `none` | invalid/byteOrderMark/0 |
| `stage-raw-surrogate` | stage | 128 | 5 | `ee4a76500d4d714ca691afe56c1fd9e0a5fbcb42d6c8f8d7178aae4ddb683cf7` | none | 5/0/0 | 0 | `none` | invalid/badUtf8/5 |
| `stage-lone-continuation` | stage | 128 | 3 | `0fd123b00f85e9b35ca0addf705a2f45e2b0b4a9944fe66457daeee1d4d16ca8` | none | 3/0/0 | 0 | `none` | invalid/badUtf8/3 |
| `stage-truncated-utf8` | stage | 128 | 3 | `228354b2bc70ffaf27934195ff14a6ec9f460c97d29e46c6ebe42a451eaa372c` | none | 3/0/0 | 0 | `none` | invalid/badUtf8/3 |
| `raw-noncharacter-fffe` | reject | 128 | 5 | `a967623f44b2e95aef4cc06b2e60b07738e8e582181199a497e2b4e2cecf54ca` | pol | 5/2/0 | 1 | `leanllvm_json_zig_walk_val_pol` | invalid/noncharacter/1 |
| `raw-noncharacter-fdd0` | reject | 128 | 5 | `f6e6f275c4eb06885c78152147d2eafe8e0802bfa40cb78efa67dc2967bd7a47` | pol | 5/2/0 | 1 | `leanllvm_json_zig_walk_val_pol` | invalid/noncharacter/1 |
| `raw-noncharacter-key` | reject | 128 | 9 | `6cbbc1225641b7f60e74b68aaa072fe51d9baedc9c24f26961f937b2ad62ce81` | pol | 9/6/0 | 1 | `leanllvm_json_zig_walk_val_pol` | invalid/noncharacter/2 |
| `raw-noncharacter-multibyte-prefix` | reject | 128 | 7 | `6b27056d985e6aca285461681896e77d902c4155308457d424e0c8af30ac3b9d` | pol | 7/2/0 | 1 | `leanllvm_json_zig_walk_val_pol` | invalid/noncharacter/3 |
| `raw-noncharacter-supplementary` | reject | 128 | 6 | `2be1e47bc91587b585fa16b9718e4dbc6b4e412f8e3cf852b72fe0675b0147be` | pol | 6/2/0 | 1 | `leanllvm_json_zig_walk_val_pol` | invalid/noncharacter/1 |
| `raw-noncharacter-escaped` | reject | 128 | 14 | `cfcb05b10cf936f7a4f4c0fd7cd7b3f42f5e16b3fa198933730a02689dc35f95` | nopol | 14/2/2 | 0 | `leanllvm_json_zig_walk_val_nopol` | invalid/noncharacter/1 |
| `utf8-anyhi-clean` | accept | 128 | 11 | `31f6980a0c9aa12fb8ff3347d175b1e088929531c62c8587b708921089fbad62` | pol | 11/4/0 | 1 | `leanllvm_json_zig_walk_val_pol` | ok/none/0 |
| `raw-noncharacter-precedence` | reject | 128 | 8 | `06c7f9c1d61e3da6c9cf44ac699d561621a565ac6e37ee2b2b1c827fd999fc74` | pol | 8/2/1 | 1 | `leanllvm_json_zig_walk_val_pol` | invalid/badEscape/2 |

Observed summary (from `expected/metadata.txt` and `compare.txt`):

```text
compare: 38 agree, 0 divergences pinned, 4 stage-only
coverage arms empty=14 nopol=12 pol=12 none=4
coverage classes accept=16 reject=20 limit=2 stage=4
```

Every arm covers at least one acceptance and one rejection; the pol arm also
holds the raw-noncharacter policy aborts, which are required agreements. The
corpus includes raw UTF-8, `any_hi`-only UTF-8, escaped
simple/BMP/paired-surrogate/unpaired-surrogate/escaped
noncharacter/raw control bodies, raw noncharacter bodies (three-byte,
supplementary-plane and multibyte-prefixed), a clean body that still activates
the `0xB7`/`0xBF` body-scan prefilter, BOM and invalid-UTF-8 staging refusals,
the 128 and 520 depth boundaries with a 600-requested clamp, and the number
fast/grammar boundary (`-1`, `1.5e3`, `12345678901234567890`, `[01]`).

## Layers compared

1. **Staged input.** Every dumped row reports `stage=agree`: the model's
   `Stage1.entryArray doc n` equals the captured padding
   `ep[0..nep+8) ++ replicate (n-nep) n`, which is exactly `n+8` slots. A
   difference reports the first index (and both values on stderr) and fails.
2. **Raw walk.** The native direct walk's result, reason, offset, count and
   ordered words are compared with the model's raw fields
   (`status/reason/offset/count/words`), and the abort refusal pair — the
   direct walk's `wrefuse` against the model's `refusal` — on every agreeing
   row. A reject row's raw result is `invalid` or the policy arm's `aborted`;
   the model's `policyFold` records which. Reasons are compared by name
   (`LOADS_REASON_*` names against the model constructors), never by number.
3. **Public outcome.** The driver recomputes the pinned fold
   (`tape_flat.c:557-586`) from the direct walk observation and requires it to
   equal the public call's status, reason, found, lit, offset, count and ordered
   words. The comparator then checks the model's exposed public pair
   (`pstatus/preason/poffset`, the same fold mirrored model-side) against the
   native public outcome and the declared class.
4. **Memory.** The public and direct tape buffers are followed by an eight-word
   canary region; on acceptance every slot in `[count, cap)` must be untouched.
   The direct call's scratch (filled with `0xCC`) must be unchanged. On a
   refusal the region at or beyond `cap` must be intact and the highest changed
   slot in `[0, cap)` is recorded as `writehigh` (0 when none changed), not
   compared.
5. **Entry/mode.** The observed arm must equal the dispatch rule applied to the
   captured `nxp/any_hi`, the recorded export and runtime policy must be that
   arm's, and the model's `cfg` echo must be the arm's.

## Raw noncharacter agreements

All three previously recorded divergences are the pinned policy scan at a raw
noncharacter inside a string body. `walkFull`'s body is a source scan and
accepts the body; the pinned `walkPol` scan aborts with the refusal pair
`(TAPE_REJECT_NONCHARACTER, offset)`. `policyFold` now composes N1's
`policyScan` over the walk's tape on the compiled policy arm
(`validateOnly && policy && anyHi`): it scans the first `TAG_STRING` record's
source body and aborts at the pinned pair, so the model records the same raw
abort and exposes the same public pair. Both halves are compared element for
element in `compare.sh`; no row carries a pin or a named divergence.

| case | fixture | native and model raw | native and model public |
| --- | --- | --- | --- |
| `raw-noncharacter-fffe` | `corpus/raw-noncharacter-fffe.json` (`22 EF BF BE 22`) | `aborted/sinkAbort/1`, `refusal=noncharacter,1` | `invalid/noncharacter/1` |
| `raw-noncharacter-fdd0` | `corpus/raw-noncharacter-fdd0.json` (`22 EF B7 90 22`) | `aborted/sinkAbort/1`, `refusal=noncharacter,1` | `invalid/noncharacter/1` |
| `raw-noncharacter-key` | `corpus/raw-noncharacter-key.json` (`7B 22 EF B7 90 22 3A 31 7D`) | `aborted/sinkAbort/2`, `refusal=noncharacter,2` | `invalid/noncharacter/2` |

All three native rows pass `pfold=agree` and the memory checks. The corpus adds
five related cases: a multibyte prefix before a three-byte noncharacter
(`c3 a9 ef bf be`, refusal offset 3), a supplementary-plane noncharacter
(`f0 9f bf be`), the same supplementary code point written as an escaped
surrogate pair (body validation rejects it, `nopol` arm), an ordinary string
`["café·"]` that contains byte `0xB7` and so activates the body-scan prefilter
while passing, and a malformed escape before a raw noncharacter where the body
verdict keeps precedence.

## Commands

```text
bash Zigolean/ReleaseFast/Differential/run.sh
bash Zigolean/ReleaseFast/Differential/checks/verify.sh
```

`run.sh` verifies the manifest, the R1 file hashes and the corpus, builds the
Zig object and the C units, runs the driver and the model, compares, and writes
`$R6_OUT/metadata.txt` (default `/tmp/r6-differential-out`). `verify.sh`
re-runs it, gates the recorded bytes and metadata, checks the undefined
symbols, and runs every control: `--control-word`, `--control-count`,
`--control-offset`, `--control-reason`, `--control-status`, `--control-arm`,
`--control-refusal`, `--control-stage`, `--control-public`, the no-op
`--control-none`, and the driver's
`--control-canary`, each required to fail (or pass, for the no-op) for its named
field.

`verify.sh` also runs `r6-driver --control-literal`, which drives the
`badLiteral` branch of the restated fold through the shipped public entry on
two partial keywords (`[tru]` and `[fals]`). The control requires the public
status, reason, offset and `lit` (`1` and `2`, offsets `4` and `5`), then
requires the restated fold to reproduce them; a whole-keyword derivation, which
reports `lit=0` for both, fails the control.

## Recorded run identity

The tracked record is `expected/metadata.txt` (sha256
`b1b3a7af79feb6353a5dc49d828d7d49401d3537ee1e0d37c8377096c7dbbeea`); the
observation streams are pinned by `expected/observations.sha256`. Every
identity below is recorded from the green run that regenerates `expected/` on
the pinned lane; the ELF hashes are build observations for that lane, not fixed
constants. In particular the recorded `walk_matched.o` `93979460…` and
`r6-driver` `9e97b737…` are **not byte-identical to the R6 build**
(`b7ca6eca…` / `96455864…`); this record makes no cross-environment
object-equality claim and does not rebuild R6's objects. Compared with
`bd5d236`, the run's metadata records one source-root difference outside the
compiled units, `source.manifest.outside_tree LeanLLVM/JSON/TapePacked.lean,`;
it is named as an input difference and is not offered as the attribution of the
`walk_matched.o`/`r6-driver` hash changes.

| artifact | sha256 |
| --- | --- |
| walk object (`walk_matched.o`) | `93979460fa89e1326c77fce78ad3b74408e8fbaee5b17797a95f75b42f2014c2` |
| native driver (`r6-driver`) | `9e97b737de7ba69fadc2d807a408a8d2ccde55230835feec6477da0529b67cb0` |
| native observation stream | `4ec009241a71263443285373e49bb57f4c67e214efff35b13cf5973bcaa01aa3` |
| model observation stream | `b1189b757251029d33e867dabbd931497194a21ac5ca2228b73dda572fb28eac` |
| staged-input dump | `495373c79a8db7334ee058b0201ce1c4fc8e247082af7acce9c8029e8a9ef083` |
| comparison output | `b77165a30d49962d20b422de843d93b4945959d9896bfa200f8d114ac00f5b7f` |

`checks/verify.sh` reproduces this run byte for byte on the pinned lane: the
metadata diff, the observation hashes, all nine mutating controls, the literal
control, the no-op control and the canary control pass.

## Public Lean entry gap

`parseBytesNativeTape` is not executable at this base. `nativeTapeRun` is an
`opaque @[extern]` constant
(`vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean:117`), and E1's
`Public/Target.lean:62-63` records the public target as stated, not proved, and
not executable in Lean; the repository declares no `lean_exe`
(`lakefile.toml`). The differential therefore compares the public C entry
`leanllvm_json_tape_flat` — compiled with the record wrappers over the three
scored Zig exports — and the model's `policyFold` exposure. No Lean-entry
execution is claimed, and its `decodeNativeOut` replay path remains a named
gap rather than a faked comparison.

**Update (2026-12-06).** A later item (`docs/planning/ROADMAP.md`, V1) built the repository's
release executable and ran the differential through `parseBytesNativeTape`;
`PUBLIC-RECORD.md` records that run. The paragraph above describes this file's
base revision and is kept unchanged.

## Limits

- This is sampled executable evidence on the tracked corpus, for the pinned
  source content, one Zig compiler/target/optimization and the recorded caller
  parameters (`cap >= n`, `max_tokens = max(n,1)`, the shipped fast path). It is
  not a proof and does not replace the repository's theorems.
- The committed fallback (`leanllvm_json_tape`), the input-length bound
  (`n >= 2^30`), capacity and `noMemory` paths, and the Lean adapter
  (`tape_abi.c`) are not exercised. The adapter is the ABI wrapper, not the
  walk; its selection is pinned by R1 and covered by the existing consumer
  check.
- The model consumes `ep/xp/nxp/any_hi` as input but `walkFull` is a source-scan
  body model: it does not consume the escape list, so the escape-list-driven
  validator remains native-only and the corpus agreement there is observed, not
  modelled.
- `policyFold` composes the policy scan model-side. The composition assumes a
  `TAG_STRING` record exists only after the body verdict accepted and the
  guarded push succeeded (`Policy/Defs.lean:34-44`, N1), and that the tape is
  in document order; it scans the record's source span `[start, stop-1)` for
  the first noncharacter and is gated on `validateOnly && policy && anyHi`, the
  compiled arm's condition. It is executable model composition over N1's
  lemmas, not a theorem about the compiled adapter.
- `walkFull` ignores `cfg`; `validateOnly/empty/policy/paddedBase/fastNum` are
  recorded as the intended mode, and `policyFold` reads only
  `validateOnly/policy` from it plus the staged `any_hi`.
- The scratch observation is one-sided: the native direct call's scratch is
  required unchanged, the model's scratch is empty and no model branch writes
  it. There is no byte comparison of scratch between the two sides.
- The partial tape on a refusal is not compared with the native `writehigh`.
  `walkFull` has an admitted divergence there: on a rejected second token the
  model omits the scalar record the pinned walk writes first
  (`ModelFull/GapTrailing.lean`). That difference is invisible in the public
  outcome.
- Staging refusals (BOM, invalid UTF-8) have no model counterpart and are
  recorded as `stage-only` rows, not as walk agreements.
- The run is single-threaded, one call per document; there is no concurrency,
  re-entrancy or interleaving claim, and no compiled-ABI or Zig-lowering
  theorem.
- The built walk object's sha256 is a build observation only. It is recorded
  with its exact command and is not compared with R1's object hash.
- A new corpus row, a different caller parameter, another compiler/target or a
  source change needs a fresh run and a fresh record.
