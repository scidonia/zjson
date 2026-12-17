# Kernel consumer differential: pinned producer against the parser model

This directory holds a sampled differential between the pinned Lean-LLVM kernel
JSON producer and the repository's verified parser model and writer. The native
side compiles the producer from the pinned C sources and calls it once per
document; the model side stages the same document with `Stage1.entryArray` and
runs `ModelFull.walkFull`. Both sides print one observation line per case, and
`compare.sh` checks the two streams.

The run reported here produced the tracked `expected/` bytes and the counts
below. It is reproducible with `bash Zigolean/ParserProof/Consumer/checks/verify.sh`.

## Pinned source

- Lean-LLVM commit: `89250da2e85080b0c4aaa4a8da87fc96863eea6c`.
- Kernel source root: `$LEAN_LLVM_SRC`, defaulting to
  `source-verification/pin.env`'s `LEAN_LLVM_SRC_DEFAULT` (`/tmp/llvm-json`).
  The tree carries `kernel/json/` and no `.git`; content hashes bind the bytes.
- Pin manifest: `source-verification/SHA256SUMS`, sha256
  `2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19`.
  Its 13 `kernel/json/` rows verify with `sha256sum -c --strict`. The manifest
  also lists `LeanLLVM/JSON/TapePacked.lean`, which is absent from the pinned
  tree and is not compiled or claimed here.
- Pinned `kernel/json/zig/walk.zig` sha256:
  `586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845`.
  This is a recorded hash only. No Zig compiler ran; the Zig transcription is
  not exercised by this differential.

## Build inputs

The native driver is compiled from the pinned `kernel/json` units with:

```text
-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I $LEAN_LLVM_SRC/kernel/json
```

Translation units and instances:

- `Zigolean/ParserProof/Consumer/KernelDriver.c`;
- `kernel/json/tape_flat.c`, `tape_native.c` (which includes `tape_walk.c`),
  `s1_block.c`, `entry.c`, `escape.c`, `utf8.c`;
- two compilations of `kernel/json/tape_flat_walk.c`, each including
  `stage2.c` under a distinct entry name:
  - `FLAT_WALK_NAME=leanllvm_json_walk_flat_nopol`, `FLAT_POLICY=0`,
    `FLAT_STAGE2_NAME=stage2_flat_nopol`;
  - `FLAT_WALK_NAME=leanllvm_json_walk_flat_pol`, `FLAT_POLICY=1`,
    `FLAT_STAGE2_NAME=stage2_flat_pol`.

Compiled headers, recorded by hash in `expected/metadata.txt`, are
`entry.h`, `escape.h`, `s1_block.h`, `s1_block_impl.h`, `stage2.h`,
`tape_bodyscan.h`, `tape_flat.h`, `tape_native.h`, `tape_pos.h`, `tape_sink.h`,
`utf8.h`. `tape_deliver.h` and the delivery entry are not compiled.

Observed toolchain:

- Lean `4.35.0`, `Lean (version 4.35.0, Release)`;
- GCC `15.3.0`, `gcc (GCC) 15.3.0`;
- no Zig on the host.

The linked driver sha256 is `099b1310a678b4698e821d2ddf83f6043268964742a81a1a0b5d0e591b5cd4cc`;
the `ModelRunner.lean` sha256 is
`6902057aa14932c6528516fa031f66bb36bd5b4a83633d8f348bb76e83450a4e`;
the case-table sha256 is
`abd5e7648f3657ca9a5c4ac219e3dbe1c49f6ea74fca6e47e273f593fe3b48bd`.

The native call is `leanllvm_json_tape_flat(doc, n, n, 128, n, rec,
max(n,1), &out)`: `max_input = n`, `max_depth = 128`, `max_tokens = n`, and
`cap = max(n,1)`. Those arguments satisfy the producer's fast-path condition
(`cap >= n`, `max_tokens >= n`), so every call is the whole-document path; the
committed fallback is not taken for this corpus.

The model runner uses `Stage1.entryArray doc n` and calls `ModelFull.walkFull`
with `validateOnly = false`, `empty = false`, `policy = false`,
`paddedBase = false`, `fastNum = false`, an empty tape, `capacity = n`, and
depth limit `128`. Every reported tape word is taken from the state's `tape`,
which the model builds through the writer's `packedWord`; the runner defines no
second record packing.

## Body-oracle use

`Zigolean/ParserProof/Consumer/BodyOracleCheck.lean` applies
`bodyOracle_of_rawBodySpan` at the tracked `object` corpus row. The
string-opening entry at document position `1` carries the admitted raw body span
`(1, 3)` (the body is the single byte `0x61`), and the application yields
`ReferenceFull.BodyOracle objectInput objectState` for
`objectInput.base.ep = Stage1.entryArray objectDoc 7`. The same module checks
that the model's own source-scan verdict accepts that body
(`ModelFull.bodyVerdict objectDoc 1 3 = none`), and its executable prints
`body-oracle object produced model-verdict=none` only when it does.
`checks/verify.sh` runs that checker and requires the exact line;
`checks/axioms.lean` prints the axiom dependencies of the application and the
producer, and the axiom gate requires the allowed set and refuses `sorryAx`.
The checker module's sha256 is
`e4c0feafbd6e3dd39fc42c5bfd72d13805b4a0bb6df4d12b2ee2cfb92c8d4b54`.

This is a corpus instance, not a per-run gate. `ModelFull.walkFull` takes no
`BodyOracle` or `RawBodySpan` argument and computes its own source-scan body
verdict, so the differential does not discharge the hypothesis per corpus
string from the executable path; the producer and its general hypothesis remain
available for other rows. The corpus is not claimed as a global `BodyOracle`
instance, and no row other than `object` is claimed. This would reopen if
`walkFull` took a body hypothesis.

## Corpus

`cases.tsv` has 17 rows: 7 `accept`, 1 `limit`, 9 `reject`. Paths are relative
to the repository root, and each document is read byte for byte.

| case | bytes | sha256 | class |
| --- | ---: | --- | --- |
| empty | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | reject |
| object | 7 | `015abd7f5cc57a2dd94b7590f04ad8084273905ee33ec5cebeae62276a97f862` | accept |
| array | 7 | `a615eeaee21de5179de080de8c3052c8da901138406ba71c38c032845f7d54f4` | accept |
| escapes | 9 | `4c4aa1fb7e5386fab206eb18ff88d4e79c260f7cffd95a51ead895b8d6b27492` | accept |
| utf8 | 12 | `0cdefd49632b8e3b5ba62136c175e6a105ed5aecf9531b5a248ec67ce0abad21` | accept |
| nested | 30 | `175d44de841e5cdb3dd9cf5de3a325f8c941bd71fd700a28f2ea1943707004c3` | accept |
| numbers | 33 | `db0e1f94cecad98b9baf089283914d5dc4be61ab3754714899c43f0bec54a5c0` | accept |
| whitespace | 21 | `de45b53e37c44aa56e43b382fe67c8d3a60977b4eaf207bddf7ce6bf935bb49f` | accept |
| deep-limit | 258 | `bf9ccb2c6b046c499dabdebed2f03905969c04d81b93b7f396977cad5d48cae7` | limit |
| refuse-unclosed | 6 | `8b0f0d75aabe01bbfba9341752c2cf7626f154e676aa791427b31aebfabc2592` | reject |
| refuse-trailing-comma | 4 | `886ad6246ed150b2930495926ba07d579307bc7fecaf4b391650dca8bae7bc66` | reject |
| refuse-badtoken | 3 | `e2de3f751ecb78216c447144c8c1f4bf9e0645c32b72a02d3ad1d1c48eec2fe7` | reject |
| refuse-float | 2 | `938db8c9f82c8cb58d3f3ef4fd250036a48d26a712753d2fde5abd03a85cabf4` | reject |
| refuse-escape | 5 | `c8fc1f7c663a6882dd143619c577379fc3b160dc10c44eaa305b9a87ec1cc5ea` | reject |
| refuse-unterminated | 4 | `aa885fb27a812abedb8978a3bb3218cbb01a22d270469b74f23995140175c462` | reject |
| refuse-colon | 7 | `767ee938616b3ef0c272d90d58a86d091f76789ba877e30c18514a88a5fdb752` | reject |
| refuse-trailing | 3 | `f71998fe363b9c29116c80b5eecf33a2fedca3b6159724384485804b71651029` | reject |

`empty` is the zero-byte boundary input. Both sides classify it as
`invalid`, reason `unexpectedByte`, offset `0`; it is a declaration-only
correction from an earlier `accept` row, not an input change.

## Commands

Run from the repository root. `run.sh` prepends the pinned Lean and GCC store
prefixes to `PATH`, and `LEAN_LLVM_SRC` defaults to `pin.env`'s
`LEAN_LLVM_SRC_DEFAULT`; set `LEAN_LLVM_SRC`, `CC`, or `CONSUMER_OUT` to
override them.

```bash
bash Zigolean/ParserProof/Consumer/run.sh
bash Zigolean/ParserProof/Consumer/compare.sh
bash Zigolean/ParserProof/Consumer/compare.sh --control-word object
bash Zigolean/ParserProof/Consumer/compare.sh --control-count object
bash Zigolean/ParserProof/Consumer/compare.sh --control-offset refuse-trailing
bash Zigolean/ParserProof/Consumer/compare.sh --control-reason refuse-trailing
bash Zigolean/ParserProof/Consumer/compare.sh --control-status object
bash Zigolean/ParserProof/Consumer/compare.sh --control-none
lake env lean --run Zigolean/ParserProof/Consumer/BodyOracleCheck.lean
bash Zigolean/ParserProof/Consumer/checks/verify.sh
```

`run.sh` compiles the pinned units, builds the model module, writes
`native.obs` and `model.obs` under `$CONSUMER_OUT` (default
`/tmp/h4-consumer-out`), compares them, and writes `metadata.txt`. It never
writes `expected/`. `BodyOracleCheck.lean` prints the object row's body-oracle
admission line. `verify.sh` re-runs `run.sh`, builds and runs the body-oracle
checker, checks the pin and tool versions, the native link's undefined symbols,
the axiom set, the recorded observation and metadata bytes, and all six
controls.

The five mutating controls each exit `1` with one
`mismatch case=<case> field=<field>` line: `words` for `object`, `count` for
`object`, `offset` for `refuse-trailing`, `reason` for `refuse-trailing`, and
`status` for `object`. `--control-none` exits `0`.

## Observed outcome

The observed run reports `compare: 17 rows agree, 0 divergences pinned`, with
per-case lines `agree case=<name> class=<class>`. `--control-none` reproduces
the same result; each mutating control fails on its named field as listed above.

- Accepted rows: 7 (`object`, `array`, `escapes`, `utf8`, `nested`, `numbers`,
  `whitespace`). Both sides emit the same count and the same ordered words on
  every accepted row: 48 packed records in total. The model's words are its
  `packedWord` pushes and the native words are the producer's own records.
- Limit row: 1 (`deep-limit`). Both sides report `status=limit`,
  `offset=128`, `count=0`, and no words. The native reason is `none` (the pinned
  depth branch sets no reason word); the model reports `depthExceeded`. That
  pair is pinned in `expected/reasons.tsv` as `not-compared` and is not compared.
- Rejected rows: 9 (`empty`, `refuse-unclosed`, `refuse-trailing-comma`,
  `refuse-badtoken`, `refuse-float`, `refuse-escape`, `refuse-unterminated`,
  `refuse-colon`, `refuse-trailing`). Both sides report `status=invalid`,
  `count=0`, no words, and agree on reason and offset on every row:
  `unexpectedByte/0`, `expectedComma/6`, `unexpectedByte/3`, `badLiteral/3`,
  `badNumber/1`, `badEscape/2`, `unexpectedEnd/0`, `expectedColon/5`,
  `trailingData/2`. No divergence row is pinned.

Observation hashes:

- `native.obs`:
  `47736efec4c1a2edcaad7895fed1c00f47c96857957c910c61ae15c33eff60a0`;
- `model.obs`:
  `de5375284787da79b2b5d48525f2b0a5ee7c21555e6c6276a287ecbcd803c27f`.

`expected/observations.sha256` and `expected/metadata.txt` were captured from
this green run; `expected/reasons.tsv` pins the nine rejection reason pairs and
the limit pair.

## Limits

- This is sampled evidence on the 17 documents in `cases.tsv`, for the pinned
  kernel content, one compiler, one target, one optimization mode, and the
  caller parameters above. Agreement on those rows is an observation, not a
  proof, and it does not replace the kernel proofs in the repository.
- It makes no universal native-correctness claim: nothing here says the pinned C
  producer is correct for arbitrary input or for documents outside `cases.tsv`.
- It makes no compiled-Zig-lowering claim. No Zig compiler ran, no Zig object was
  built, and the pinned `walk.zig` appears here only as a recorded hash. The
  compiled path is the C producer.
- It makes no compiled-ABI theorem. The native call and the model call are
  compared through their emitted observations, not through a proved relation
  between the compiled object and the model.
- It makes no general exact-diagnostics claim. Reason and offset agreement is
  observed on this corpus's nine rejection rows only. On the limit row the two
  sides use different reason vocabulary (`none` against `depthExceeded`), and
  the comparator deliberately does not compare that field.
- A kernel-only reason name never compares equal to a shared reject name. The
  shared vocabulary is `unexpectedEnd`, `unexpectedByte`, `badLiteral`,
  `badNumber`, `badEscape`, `unpairedSurrogate`, `noncharacter`,
  `controlCharacter`, `expectedColon`, `expectedComma`, `trailingData`; a
  kernel-only name such as `unterminatedString`, `badUtf8`,
  `expectedCloseBracket`, `expectedCloseBrace`, or `byteOrderMark` lies outside
  it, so the comparator fails an unpinned pair rather than treating the two
  names as the same reason. If the producer emitted one, the observed pair would
  have to be pinned in `expected/reasons.tsv` with verdict `divergence`: a
  vocabulary divergence recorded as such, not reconciled. No such row occurs on
  this corpus; all nine rejection rows carry shared names on both sides and are
  pinned as `agree`.
- The model's admitted coverage is narrower than the pinned walk's: the run is
  policy-free (`policy = false`), `walkNopolFull` and `walkPolFull` are both
  `walkFull`, the model does not reproduce the escape-list cursor, its body
  verdict is the source scan, and the policy/`anyHi` abort is not reproduced.
- The corpus excludes noncharacters, unpaired surrogates, invalid UTF-8, and the
  producer's input-length and capacity limits (`inputTooLong`,
  `outOfCapacity`, `noMemory`). No call takes the committed fallback, because
  the fast-path condition always holds. The evidence is single-threaded only:
  the driver makes one call per document in one thread, and nothing here speaks
  to concurrent, re-entrant, or interleaved use of the producer.
- The model's entry array is `Stage1.entryArray`. This record does not claim that
  the compiled stage-1 output equals it; that identification is not proved here.
- A new corpus row, a different caller parameter, another compiler or target, or
  a change to the pinned producer would need a fresh run and a fresh record;
  none of the sentences above extend to it.
