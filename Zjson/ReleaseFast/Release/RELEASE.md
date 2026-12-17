# ReleaseFast release record

This is the release record for the ReleaseFast surface of the stock-Zig JSON
parser. The `releaseClaim` bundle — the conditional public-boundary theorem,
the 50-row branch disposition table, the assumption register and the pinned
build inputs — is in `Zigolean/ReleaseFast/Release/Claim.lean`. The public JSON
guarantee is the all-input theorem `publicTarget_of_realization :
NativeObjectRealization → publicTarget` in
`Zigolean/ReleaseFast/Public/RealizationWiring.lean`, with the per-input
composition `publicTargetAt_of_releasePremises` under the one-field
`ReleasePremises bs` bundle (`image`) and the success, refusal and
bounded-completeness corollaries `produced_native_sound`,
`produced_native_refuses` and `produced_native_complete`. The earlier
`ExecutionFacts` audit is historical: `noUniversalExecutionFacts`,
`noUniversalCleanEvenWithAllocation` and
`noUniversalPrefilterEvenWithAllocation` refute its universal `clean` and
`prefilter` facts. The earlier bridge route,
`publicTarget_of_bridge` conditional on the nine-field `NativeEntryBridge`, is
kept as refuted history; its contracts and pinned register are bundled by
`BridgeDelivery` in `Zigolean/ReleaseFast/Public/Delivery.lean`. The record adds the prose, the
pinned source and build identity, the current differential identity with the
superseded R6 run, the R7 measured build identity, the measured public entry,
and the rebuild instructions. It states no proof the Lean modules do not; every
measured hash and differential result below is labelled as a recorded
observation; the pinned source identity is a declaration the check compares
with the pin; and the modules carry no hash fact this record does not so label.

## Claim

Over the derived staged entry — an input satisfying `AdapterPre`, a
`StageRun a (.staged st)` into the pin's staged geometry, and the named
body-safety premise `StagedBodySafe st`, plus the adapter replay premise
`the adapter bad-UTF-8 refusal replay a expose` for the early-refusal clause — the dispatched walk:

- accepts exactly when the pinned reference `parseBytes` accepts, and on an
  accepting reference parse the tape is the staged tape plus `packedTokens`, the
  count is the token count, the error is `ok/none/0`, the refusal is unchanged,
  and `Frame` holds (`PublicBoundary.accepts`, `PublicSuccess`);
- maps `.invalid` onto a reference `ParseError.invalid` and `.limit` onto the
  reference `.depthExceeded` (`PublicBoundary.invalid`, `PublicBoundary.limit`);
- never returns `.aborted` on the `stagedWalk` staged domain
  (`PublicBoundary.notAborted`, supported by `staged_abort_free`); this is the
  model walk, not the policy-aware `pinnedWalk`, whose separate policy-abort
  exit is `pinnedWalk_terminates`' `PinnedWalkAborts` branch;
- on `TokenAligned` exposes exactly the reference rejection reason and offset
  through `pinErrorFull` for any `WalkConfig` (`publicExactRejection`);
- has a five-outcome early-refusal set (`staged`, `byteOrderMark`,
  `badUtf8 off`, `allocFail`, `adapterNoMemory`) in which BOM is the reference's
  `byteOrderMark` and bad UTF-8 is a reference invalid error with its `expose`
  image (`earlyRefusal`).

The same claim bundles the 50-row branch disposition table (`coverageRows`,
`coverage_ids`, `coverage_tally = ⟨29, 6, 1, 5, 9⟩`), the assumption register
(`TrustedCore`), and the pinned build inputs (`PinnedBuild`), so the release
claim is one statement.

`TrustedCore` also carries the two boundary surfaces the policy milestone added.

- `narrowed`: `NarrowedBoundarySurface` (`Boundary/Split.lean`). Under
  `AdapterPre`, `StageRun a (.staged st)`, the narrowed premise
  `StagedBodyClean` (terminated raw spans and a per-body UTF-8 slice) and the
  named prefilter soundness `StagedPrefilterSound`, each read entry's policy
  body step is either the model body step with the reference verdict relation
  holding, or refuses with the tape pair `(noncharacter, quote + 1 + at)` and
  the separate internal `aborted/sinkAbort` offset `quote + 1`, while the
  reference scan refuses the span; on the skipping path (`anyHi = false`) the
  no-noncharacter fact is derived from the prefilter, and `PublicBoundary`
  follows.
- `composed`: `ComposedBoundarySurface` (`Boundary/Refusal.lean`). On the same
  premises, the skipping path is the old `PublicBoundary`; on the scanning path
  each refusal carries the exposed public pair
  `adapterOut = some ⟨.invalid, .noncharacter, quote + 1 + at⟩`
  (`PolicyRefusalBoundary`, `scanPath_refusal_exposed`), the internal abort and
  the public invalid result stay distinct channels
  (`policyRefusal_channels_distinct`), and the composed walk never aborts
  (`stagedWalk_noAbort`).

The policy step these surfaces cite is `Policy.policyBodyFull_of_noncharacter`:
on an admitted span `RawSpanOk` whose model body verdict is `none`, a policy
noncharacter makes the body step abort at `quote + 1 + at` with internal offset
`quote + 1`; `policyBodyFull_of_invalid` fixes validation precedence, and
`policyBodyFull_of_clean` makes the step inert on a clean body.
`Policy.adapterOut_policyBodyFull` renders the abort as the public invalid
result at the refusal offset.

The claim remains conditional on `StagedBodySafe`, `AdapterPre` and the adapter
reference replay. It is not a compiled-object, Zig-lowering, adapter-memory or
benchmark-entry claim; the public source walk is `pinnedWalk`, which uses the
policy-aware body step, and the remaining body/staging premises and the `image`
realization are named below.

### Public entry

The current guarantee is the all-input theorem `publicTarget_of_realization`
in `Zigolean/ReleaseFast/Public/RealizationWiring.lean`: from the environmental
realization `NativeObjectRealization` it concludes `publicTarget`, where
`publicTarget := ∀ bs, publicTargetAt bs`. The per-input composition is
`publicTargetAt_of_releasePremises` under the one-field `ReleasePremises bs`
bundle (`image`), and the success, refusal and bounded-completeness corollaries
are `produced_native_sound`, `produced_native_refuses` and
`produced_native_complete`. The earlier repaired `ExecutionFacts` theorem in
`Zigolean/ReleaseFast/Public/Repaired.lean` is historical audit material: it
was conditional on nine universal hypotheses, and the audit refuted two of
them.

| declaration | type | module |
| --- | --- | --- |
| `publicTargetAt_of_releasePremises` | `(bs : ByteArray) → ReleasePremises bs → publicTargetAt bs` (per input) | `Zigolean/ReleaseFast/Public/Composition.lean` |
| `publicTarget_of_realization` | `NativeObjectRealization → publicTarget` (all input) | `Zigolean/ReleaseFast/Public/RealizationWiring.lean` |

The JSON proof North Star is termination, soundness and bounded completeness for the public entry.

The current guarantee is the all-input theorem `publicTarget_of_realization : NativeObjectRealization → publicTarget`, where `publicTarget := ∀ bs, publicTargetAt bs`. For every input `bs`, a successful native call returns a tape whose input is `bs` and whose ordered tokens and count are the reference `parseBytes` tape's, with extent `16 + 8 * count`; `produced_native_sound` also decodes it to a `ValidDocument bs v`. A refusal returns the reference parser's exact `ParseError` (`produced_native_refuses`), and an over-limit input is covered by the target: both entries refuse it as `.inputTooLong`. Bounded completeness is the corollary `produced_native_complete`: for `ValidDocument bs v` within the default input, depth and token limits (`bs.size ≤ Limits.default.maxInput`, `v.depth ≤ Limits.default.maxDepth`, `v.tokenCount ≤ Limits.default.maxTokens`), the entry succeeds and decodes to that same `v`; it requires `ReleasePremises bs`, which `NativeObjectRealization` supplies at every input, so its realization scope is that same all-input assumption, not an unconditional theorem.

The earlier `ExecutionFacts` audit is historical: `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation` refute its universal `clean` and `prefilter` facts. The bridge route is history as well: `publicTarget_of_bridge` is vacuous, and `noNativeEntryBridge` proves `NativeEntryBridge` is uninhabited.

The per-input composition is `Zigolean/ReleaseFast/Public/Composition.lean`, which proves `publicTargetAt_of_releasePremises`: under `ReleasePremises bs`, `publicTargetAt bs` holds. `ReleasePremises` has one field, `image`: `image` is the writer/ABI object layout (`NativeObjectImage`); the scanning arm's reference-to-model direction is the theorem `producedPremises_polRefines`; the repaired walk's soundness is the proposition `WalkSound`, proved by `walkSound`, and `noncharBytes_pinnedWalk_aborted` records the raw U+FDD0 refusal. `walkAccepts`, `replay`, `utf8`, `term`, `prefilter` and `utf8Refuses` are discharged as theorems at every produced staging, not bundle fields. The bundle is conditional per input: the repaired `pinnedWalk` refuses the raw U+FDD0 document (`noncharBytes_pinnedWalk_aborted`), and the old staged-walk counterexample is historical. The all-input form is `publicTarget_of_realization : NativeObjectRealization → publicTarget`: `NativeObjectRealization` supplies the writer/ABI object image at every input, so `image` is the only remaining trust row and the result stays conditional on that assumption. The mathematical rows of the bundle are inhabited at `emptyBytes` (`releasePremises_residual_holds_at_empty`).

Soundness, refusal and bounded completeness are conditional on `ReleasePremises bs`; `producedExecution_terminates` covers the modeled produced execution. The repaired source walk's termination is the theorem `pinnedWalk_terminates`: at every staged payload of a permitted, resource-sufficient execution the repaired walk either takes the policy-abort exit (`PinnedWalkAborts`) or is the bounded model walk (`PinnedWalkBounded`), and `producedCall_returns` proves the produced source call returns at every input within the default input limit. That model/source termination is not compiled-entry termination: compiled-entry termination is the `ExternalAssumption.zigCompilerFidelity` trust row, not a theorem, because `CompilerProgressTransfer` is a hypothesis with no Lean witness and `nativeTapeRun` is opaque. `PublicBoundary.notAborted` is over `stagedWalk`, the model walk, so it does not contradict the separate `pinnedWalk` policy-abort exit.

The trust rows are explicit: `NativeObjectRealization` is the environmental realization, the returned object equals the source image, and it derives `publicTargetAt_of_realization`, `producedPremises_of_realization` and `releasePremises_of_realization`; `SourceWriteLink` is not proved inhabited, though `sourceWriteLink_realization` would derive the realization from it; compiled-call progress is the assumed `CompilerProgressTransfer`, consumed through `compiledCall_progress`; and `zigCompilerFidelity` carries the stock-compiler obligation. No compiled-entry termination theorem is stated. The benchmark and the executable differential are unaffected.

The refutations are kernel-checked in
`Zigolean/ReleaseFast/Public/ExecutionFactsCounterexample.lean`, built as
`Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample`: `noUniversalExecutionFacts`,
`noUniversalCleanEvenWithAllocation` and `noUniversalPrefilterEvenWithAllocation`.
The lone double quote (`22`) refutes universal `clean`; the quoted raw U+FDD0
(`22 EF B7 90 22`) refutes universal `prefilter`; both counterexamples use a
runtime with sufficient allocation.

The nine facts are separate hypotheses of the quantified theorems, in
`executionFactFields` order, each with its source statement and the pin
assumption that carries it:

| field | statement | assumption |
| --- | --- | --- |
| `overLimit` | `an input above the default limit has a nonzero producer status word` | `abiObjectLayout` |
| `bomStatus` | `the byte-order-mark staging branch has a nonzero producer status word` | `abiObjectLayout` |
| `utf8Status` | `the bad-UTF-8 staging branch has a nonzero producer status word` | `abiObjectLayout` |
| `utf8Refuses` | `the bad-UTF-8 staging branch's reference parse is refused` | `adapterRefusalReplay` |
| `stagedStatus` | `on a staged outcome the status word is zero exactly when the compiled model accepts` | `nativeDecisionAgreement` |
| `clean` | `the staged walk body is clean` | `externContracts` |
| `prefilter` | `the staged walk's noncharacter prefilter is sound` | `externContracts` |
| `layout` | `on a zero status the object is the header plus one record per walk word, in walk order` | `abiObjectLayout` |
| `polRefines` | `on the scanning arm a reference success is a model acceptance` | `nativeDecisionAgreement` |

`executionFactFields_complete`, `executionFactFields_named` and
`executionFactFields_pinned` prove that every field occurs, every statement is
nonempty, and every carrying assumption is a member of the pin's
`externalAssumptions`. The five source-to-native obstacles are the safety
register's `BoundaryItem` rows, each mapped to its R1 assumption:

| item | statement | assumption |
| --- | --- | --- |
| `externBodyTrust` | `the five llzig_* extern bodies are trusted and satisfy their recorded contracts` | `externContracts` |
| `cMemoryAbiFidelity` | `the model's extents, bytes and scalar values agree with the compiled pinned C state, and the calling convention is as recorded` | `abiObjectLayout` |
| `stockZigTranscription` | `the inventory's walk transcription is the pinned stock Zig source (sha256 pinned, not a kernel term)` | `zigCompilerFidelity` |
| `noFallback` | `TAPE_ABI_ENTRY is a compile-time selection with no runtime fallback` | `noFallback` |
| `writerContract` | `the writer body satisfies PushRecPre -> PushRecPost and is consumed at the staged capacity` | `abiObjectLayout` |

`trustBoundary` inhabits the `TrustBoundary` record: `trustBoundaryItems`
equals `boundaryItems` by `rfl`; the five items are complete, named and pinned;
the nine facts' carrying assumptions are pinned; and the pin's external
assumptions are named. The boundary is recorded, not assumed.

The transitive axiom report is the 18-line census at `Zigolean/ReleaseFast/Public/Repaired.lean:281-298`, one result per declaration in declaration order:

```text
info: Zigolean/ReleaseFast/Public/Repaired.lean:281:0: 'Zigolean.ReleaseFast.Public.ExecutionFactsField' does not depend on any axioms
info: Zigolean/ReleaseFast/Public/Repaired.lean:282:0: 'Zigolean.ReleaseFast.Public.ExecutionFactsField.statement' does not depend on any axioms
info: Zigolean/ReleaseFast/Public/Repaired.lean:283:0: 'Zigolean.ReleaseFast.Public.ExecutionFactsField.assumption' does not depend on any axioms
info: Zigolean/ReleaseFast/Public/Repaired.lean:284:0: 'Zigolean.ReleaseFast.Public.executionFactFields' does not depend on any axioms
info: Zigolean/ReleaseFast/Public/Repaired.lean:285:0: 'Zigolean.ReleaseFast.Public.executionFactFields_complete' depends on axioms: [propext]
info: Zigolean/ReleaseFast/Public/Repaired.lean:286:0: 'Zigolean.ReleaseFast.Public.executionFactFields_named' does not depend on any axioms
info: Zigolean/ReleaseFast/Public/Repaired.lean:287:0: 'Zigolean.ReleaseFast.Public.executionFactFields_pinned' depends on axioms: [propext]
info: Zigolean/ReleaseFast/Public/Repaired.lean:288:0: 'Zigolean.ReleaseFast.Public.trustBoundaryItems' does not depend on any axioms
info: Zigolean/ReleaseFast/Public/Repaired.lean:289:0: 'Zigolean.ReleaseFast.Public.TrustBoundary' depends on axioms: [propext]
info: Zigolean/ReleaseFast/Public/Repaired.lean:290:0: 'Zigolean.ReleaseFast.Public.trustBoundary' depends on axioms: [propext, Quot.sound]
info: Zigolean/ReleaseFast/Public/Repaired.lean:291:0: 'Zigolean.ReleaseFast.Public.publicTargetAt_of_status_output' depends on axioms: [propext, Quot.sound]
info: Zigolean/ReleaseFast/Public/Repaired.lean:292:0: 'Zigolean.ReleaseFast.Public.publicTargetAt_of_executionFacts' depends on axioms: [propext, choice, Quot.sound]
info: Zigolean/ReleaseFast/Public/Repaired.lean:293:0: 'Zigolean.ReleaseFast.Public.allocationSufficientTarget_of_executionFacts' depends on axioms: [propext, choice, Quot.sound]
info: Zigolean/ReleaseFast/Public/Repaired.lean:294:0: 'Zigolean.ReleaseFast.Public.publicTarget_of_executionFacts' depends on axioms: [propext, choice, Quot.sound]
info: Zigolean/ReleaseFast/Public/Repaired.lean:295:0: 'Zigolean.ReleaseFast.Public.witness_executionFacts' depends on axioms: [propext, choice, Quot.sound]
info: Zigolean/ReleaseFast/Public/Repaired.lean:296:0: 'Zigolean.ReleaseFast.Public.witness_agreement' depends on axioms: [propext, Quot.sound]
info: Zigolean/ReleaseFast/Public/Repaired.lean:297:0: 'Zigolean.ReleaseFast.Public.witness_families' depends on axioms: [propext, choice, Quot.sound]
info: Zigolean/ReleaseFast/Public/Repaired.lean:298:0: 'Zigolean.ReleaseFast.Public.repairedTargetStatus' does not depend on any axioms
```

No line names an axiom outside `propext`, `choice` (`Classical.choice`) and
`Quot.sound`, the repository's allowed set; seven declarations depend on no
axiom; and no line reports `sorryAx`. `README.md` and
`docs/planning/zigolean-current-handoff.md` cite this block by
`Zigolean/ReleaseFast/Public/Repaired.lean:281-298` rather than duplicating it.

The earlier bridge route is retained as history. The bridge `NativeEntryBridge` is uninhabited.
`Zigolean/ReleaseFast/Public/NativeBridgeCounterexample.lean` proves
`noNativeEntryBridge : ¬ NativeEntryBridge`: on the empty byte array both the
input-length and the capacity guards pass, so the staging relation admits
`.adapterNoMemory`, while the bridge's universal `noAlloc` field excludes
every allocation outcome at that input. `publicTarget_of_bridge` is vacuous,
and `nativeEntryContracts_of_bridge` yields the two entry contracts only from a
bridge inhabitant; the refutation is of the bridge specification, not the
executable. Every bridge field is a row in the pin's `externalAssumptions`,
fixed by `bridgeFields_complete`, `bridgeFields_named` and
`bridgeFields_pinned`, with

```text
bridgeFields.length = 9
```

The nine fields and the pin assumption that carries each:

```text
| .overLimit => .abiObjectLayout
| .run => .abiObjectLayout
| .premises => .externContracts
| .statusModel => .nativeDecisionAgreement
| .statusEarly => .abiObjectLayout
| .noAlloc => .abiObjectLayout
| .utf8RefusalReplay => .adapterRefusalReplay
| .layout => .abiObjectLayout
| .polRefines => .nativeDecisionAgreement
```

`Public/Delivery.lean` bundles the contracts, the target and the pinned
register as `BridgeDelivery`; `bridgeDelivery` builds the bundle from a bridge
inhabitant and `deliveryRecord_bridge` reaches `publicTarget` through the
delivery record. The repaired theorem above does not use the bridge.
The measured benchmark and the executable differential are unaffected.

## Pinned source identity

These literals are exactly `scoredSourcePin` in
`Zigolean/ReleaseFast/Pin/Entry.lean`; the record-check script compares them
with that declaration.

| field | value |
| --- | --- |
| repository | `https://github.com/scidonia/lean-llvm` |
| branch | `dag/json-perf` |
| commit | `89250da2e85080b0c4aaa4a8da87fc96863eea6c` |
| theorem reference | `dcfcb07491d200cde9179b59e044a0f49a3db722` |
| `walk.zig` | `586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845` |
| `walk_matched.zig` | `0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5` |
| `tape_flat.c` | `e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016` |
| `tape_abi.c` | `409ce2b2ee0e351ca2ab01b30260ac8899cb93bbc6e9d439b6ddf7e73f0705a5` |
| `c_helpers.c` | `8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394` |
| `build.sh` | `1f0bdf118300ba283e6398102b2f9955646f9b76a6cdc239dae012ce1d19f5ba` |
| tree archive | `64bcf1d174e0419cd3b34874e4299414baf27a4b3e4241394ea6e4dc78e238bc` |
| `SHA256SUMS` | `2ce7108d16223e903b5a9adc56df5f687119451220977d979c17dc99e61dcb19` |

Separately, the R6 and R7 records note that `source-verification/SHA256SUMS`
lists 13 verified `kernel/json` rows; that is the manifest's verified-row count,
not a `SourcePin` field. `SourcePin.sums` is the sha256 of the manifest file
itself.

## Build configuration

Zig `0.17.1`, target `x86_64-linux-gnu`, CPU `x86_64_v3+pclmul`.

Run-state limit: the remote build used a path-materialized scratch manifest; the scratch manifest is a run-state artifact, not a pinned input, and the pinned identity remains `lake-manifest.json` at the recorded revision.

The R1 recorded flags (`scoredWalkFlags`, `scoredCFlags`, `scoredAdapterFlags`
in `Pin/Entry.lean`) are:

```text
build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json
-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json
-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/y4gc7as7p7p161wsiq8r33zclw43nff8-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden -I kernel/json -DTAPE_ABI_ZIG=1
```

The R7 measured configuration (from `Benchmark/RECORD.md`, "Configuration
identity") used a different Lean store path in the adapter include, so its
adapter flags are kept as a distinct literal and are never merged with the R1
flags:

```text
build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json
build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseSafe -fPIC -fcompiler-rt -I kernel/json
-DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1
-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json
-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden -I kernel/json -DTAPE_ABI_ZIG=1
```

## R7 measured build identity

By sha256 from the R7 run, copied from `Benchmark/RECORD.md`, "Built identity,
by sha256 from this run":

```text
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

The R7 fast walk object `f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0`
and the R7 safe walk object
`db2aa8be4b9fb461dfcd35aed84c645ef919268275363ed4e6b671c58851b11f` are harness
build observations recorded by the R7 run. They are not a relation to the Lean
model, and the ELF object hash is not reproducible across build environments.

The same R7 run recorded these observations, which label the corpus and host
the object hashes belong to:

- host digest `08c02b3c1b0449638f49898630c4d487acc645ccd35091d7258252ab1d8cb302`
- corpus manifest `890bda80e88f40e3b916591b31191e68978c7be3f804360042b406668163c3a2` (10 valid documents)
- refusal table `1ebe601d1344a95a88c7f84eaca04836c41bb8fd6d81f0723490b9c3f1236031` (18 refusal documents)

## Policy milestone: differential agreements

The differential's current recorded run reports

```text
compare: 38 agree, 0 divergences pinned, 4 stage-only
coverage arms empty=14 nopol=12 pol=12 none=4
coverage classes accept=16 reject=20 limit=2 stage=4
```

and no row carries a pin or a named divergence. The three cases formerly
recorded as divergences are required agreements through the scored policy arm;
the model-side composition is `policyFold` (`Differential/PolicyFold.lean`),
which composes `Policy.policyScan` over the walk's tape on the compiled policy
arm and exposes the refusal pair as the public invalid result:

| case | fixture | native and model raw | native and model public |
| --- | --- | --- | --- |
| `raw-noncharacter-fffe` | `corpus/raw-noncharacter-fffe.json` (`22 EF BF BE 22`) | `aborted/sinkAbort/1`, `refusal=noncharacter,1` | `invalid/noncharacter/1` |
| `raw-noncharacter-fdd0` | `corpus/raw-noncharacter-fdd0.json` (`22 EF B7 90 22`) | `aborted/sinkAbort/1`, `refusal=noncharacter,1` | `invalid/noncharacter/1` |
| `raw-noncharacter-key` | `corpus/raw-noncharacter-key.json` (`7B 22 EF B7 90 22 3A 31 7D`) | `aborted/sinkAbort/2`, `refusal=noncharacter,2` | `invalid/noncharacter/2` |

The corpus adds five cases: a multibyte prefix before a three-byte
noncharacter (refusal offset 3), a supplementary-plane noncharacter, the same
supplementary code point written as an escaped surrogate pair (body validation
rejects it on the `nopol` arm), an ordinary string `["café·"]` that contains
byte `0xB7` and activates the body-scan prefilter while passing, and a
malformed escape before a raw noncharacter where the body verdict keeps
precedence.

These are recorded executable observations on the tracked corpus, one
compiler, one target and one set of caller parameters; they are not a proof
and not a kernel term.

`Policy/Divergences.lean` records the three fixtures as the policy lemma's
targets: the policy step aborts at the recorded pair while the old model body step
still accepted. That old `walkFull` divergence is historical: the public source
walk is `pinnedWalk`, which runs the policy-aware body step. The differential
agreement is measured on the composed `policyFold` exposure.

The run compares the public C entry `leanllvm_json_tape_flat`, compiled with
the record wrappers over the three scored Zig exports, against the model's
`policyFold` exposure. That run is not a Lean-entry execution: `nativeTapeRun`
is an `opaque @[extern]` constant, and the run predates the repository's
`lean_exe` targets; the public-entry differential below executes the entry
through them. The build is Zig 0.17.1, `x86_64-linux-gnu`, `x86_64_v3+pclmul`,
`ReleaseFast`, with Lean 4.35.0, over the recorded corpus; the run identity is
the metadata and six artifacts below.

## Differential identity

From `Differential/RECORD.md`, "Recorded run identity" — the current recorded
run:

| artifact | sha256 |
| --- | --- |
| tracked metadata (`expected/metadata.txt`) | `b1b3a7af79feb6353a5dc49d828d7d49401d3537ee1e0d37c8377096c7dbbeea` |
| walk object (`walk_matched.o`) | `93979460fa89e1326c77fce78ad3b74408e8fbaee5b17797a95f75b42f2014c2` |
| native driver (`r6-driver`) | `9e97b737de7ba69fadc2d807a408a8d2ccde55230835feec6477da0529b67cb0` |
| native observation stream | `4ec009241a71263443285373e49bb57f4c67e214efff35b13cf5973bcaa01aa3` |
| model observation stream | `b1189b757251029d33e867dabbd931497194a21ac5ca2228b73dda572fb28eac` |
| staged-input dump | `495373c79a8db7334ee058b0201ce1c4fc8e247082af7acce9c8029e8a9ef083` |
| comparison output | `b77165a30d49962d20b422de843d93b4945959d9896bfa200f8d114ac00f5b7f` |

`checks/verify.sh` reproduces this run byte for byte on the pinned lane. The
objects are build observations for that lane; the record makes no
cross-environment object-equality claim, and the current objects are not
byte-identical to the R6 run's.

### Historical R6 run (superseded)

The R6 run recorded a different corpus and object set. Its identity is kept as
history, not as the current identity, and `Differential/RECORD.md` no longer
pins it:

| artifact | sha256 |
| --- | --- |
| walk object (`walk_matched.o`) | `b7ca6eca9ce2ca73f00dfa268a2573d2d6975c52f3557b267b792cc7bee1b030` |
| native driver (`r6-driver`) | `96455864e3bd981cac94fb5d7212b0412c966f2fef362449bb54cdde8b31c293` |
| native observation stream | `720106de0a6908594cbc75083a2fb3e8282c90f8a806c92b595d3796ed3366a2` |
| model observation stream | `2ba8f8aaa8217c2ef1b64919b148bd2842c34a479bdf4a057863a77fe5dcd281` |
| staged-input dump | `9e508e40b269eb20a2d1691b54bb8a8a753bfaf9120a9b5dc40c3903a750da43` |
| comparison output | `9de30ad6513182280676eee528c5befdfe8d6290f5cb066ac7a14e98d30221fb` |

The R6 tracked metadata was `expected/metadata.txt`, sha256 `d7dde3eb…`; it
recorded three divergences and is superseded by the run above.

## Measured public entry

The public-entry differential (V1) ran the repository-built `lean_exe` through
the public entry over the 45 rows of `public-cases.tsv`: 45 rows agree, 0
divergences, with the observation stream `public.obs` sha256
`1200f77f75bbe1405d0276d094c4b11f0e374f62f4df5006f7b80f16d245d59c`. The four
staging rows are ordinary exact refusals through the entry, the depth rows use
the 520 clamp, the limit row returns `inputTooLong`, and both fallback lanes are
exercised; the producer control and the ten mutating controls are recorded in
`Differential/PUBLIC-RECORD.md`. The V1 release executable
`7c1ac599060422c81d804f4bd503630e045fcba02ae1844c401590411817306b` and its Zig
archive `16ac36bed290e61c029407756f21688d00ea9cf7fcfba318aa90e9612a1067a3` are
recorded as provenance, and their timing was not measured.

The V2 measurement used a different, rebuilt release candidate, sha256
`69712c88bac30d37b48292d5bebaeffaade0c006ff809780b43216f1229e00b2`, with Zig
archive
`7aa3cfa700177e32190c562ac5441052111b4e18d18c2b8a0d362fb2c194f9e9` and baseline
archive
`7f4fb026e12d56f3f6b59eceace8e02154ae53016472ddbaf1c2cfaf84f1ae09`. It was
built once from a clean `87e66e1` checkout with
`Zigolean/ReleaseFast/Differential/public-build.sh` under the V2 recorded
configuration in `Zigolean/ReleaseFast/Benchmark/expected-v2/metadata.txt` and
`Zigolean/ReleaseFast/Benchmark/expected-v2/differential/metadata.txt` (Lean
4.35.0, Zig 0.17.1, `x86_64-linux-gnu`, `x86_64_v3+pclmul`, `ReleaseFast`,
Lean store path `bkkg0bxf…`), and is
labelled a rebuilt release candidate, never V1; no byte-identity to the V1
executable is claimed.

Before timing, the measured candidate passed the same public-entry differential
through the same file: 45 rows agree, 0 divergences, with `public.obs`
byte-identical to the tracked V1 stream above. The V2 capture then passed its
28-row equality gate (28 of 28 rows byte-identical) and recorded, in parts per
million, a process-mode end-to-end median of `1.003073` (`1003073` ppm) and an
in-process walk median of `0.948489` (`948489` ppm). The process block is the
end-to-end gate over the release executable against the C route; the in-process
block is the `walk-zig` ÷ `walk-flat` walk gate. Both are measurements of the
named executables under the recorded host, corpus and limits; neither is a
theorem and neither is a `publicTarget` result.

The reproduction paths are recorded by their own records:
`Zigolean/ReleaseFast/Differential/public-build.sh`, `public-run.sh` and
`checks/verify-public.sh` for the public-entry differential, and
`Zigolean/ReleaseFast/Benchmark/checks/verify-e2e.sh` for the V2 capture.

This revision does not rebuild or re-measure the executable. The identity and
timings above belong to `87e66e1` and to the V2 configuration; a rebuild at the
tag revision is a separate measurement, and a different executable hash must
not reuse these numbers.

The revision to tag is the commit that carries this record on
`dag/zigolean-subset`, based on `5f7352e`. The measured artifact's source
revision is `87e66e1`, which is not the tag revision: the tag marks this
record, and no byte-identity between the tag tree and the measured build is
claimed.

## Remaining assumptions and owners

| register row / obligation | premise | owner |
| --- | --- | --- |
| `bodySpanGeometry` (R3 A1) | `StagedBodySpan st`: per-read-span terminated geometry | E2 (`Public/Staging.lean`, `Public/Walk.lean`) |
| `bodyUtf8Slice` (R3 A1b) | `StagedBodyUtf8 st`: per-read-body UTF-8 slice | E2 |
| `prefilterSoundness` (R3 A2) | `StagedPrefilterSound st`: nopol/empty prefilter soundness | E2 |
| `polNoRawNoncharacter` (R3 A3) | `StagedBodySafe.noncharacter`; the skip path derives it from the prefilter and `anyHi = false` | E2 |
| `modelSourceNoncharacter` (R3 A4) | model/source alignment for raw noncharacters | E2/E3 |
| `sourceAbortChannel` (R3 A5) | the compiled adapter's exposure of an aborted result is not identified with the model-side `adapterOut` rendering | E3 (`Public/Output.lean`) |
| `escapeListRepresentation` (R3 A6) | escape-list representation beyond length | E2 |
| `unterminatedBodySpans` (R3 A7) | unterminated string spans outside `StagedBodySpan` | E2 |
| `walkBodyStepWiring` | the public source walk is `pinnedWalk`; it runs the arm-selected body step and records compiled agreement through the image/status realization | E2 |
| `adapterRefusalReplay` | `the adapter bad-UTF-8 refusal replay a expose` | E3 |
| public entry (`publicTarget`) | the all-input theorem `publicTarget_of_realization : NativeObjectRealization → publicTarget`; internally the one-field `ReleasePremises bs` bundle (`image`, `NativeObjectImage`), with `polRefines`, `walkAccepts`, `replay`, `utf8`, `term`, `prefilter` and `utf8Refuses` discharged at every produced staging; the trust rows are `NativeObjectRealization`, `SourceWriteLink` with no supplied inhabitant, the assumed `CompilerProgressTransfer`, and `zigCompilerFidelity`; the earlier `ExecutionFacts` audit is historical, with its universal `clean` and `prefilter` facts refuted, and the bridge route is refuted history (`noNativeEntryBridge`) | E3 (`Public/RealizationWiring.lean`) |
| `safety` (`externBodyTrust`, `cMemoryAbiFidelity`, `stockZigTranscription`, `noFallback`, `writerContract`) | the five source-to-native items | E3 (`Public/Delivery.lean`) |
| compiled bridge / compiled-object / Zig lowering | no theorem relates the model or the ABI record to a compiled object, and none relates the source to Zig lowering | E3; `Public/FREEZE.md` §8-9 |
| lane-scoped benchmark identity | R7 numbers are harness walk-arm observations; ELF object hashes are lane observations; the R6 and R7 harnesses are separate objects | V2 |

## Rebuild instructions

The differential is re-run and checked with:

```bash
bash Zigolean/ReleaseFast/Differential/run.sh
bash Zigolean/ReleaseFast/Differential/checks/verify.sh
```

The stock walk object is built with exactly the command recorded in
`Differential/RECORD.md`, "Pinned source and build":

```text
$ZIG build-obj $LEAN_LLVM_SRC/kernel/json/zig/walk_matched.zig \
  -target x86_64-linux-gnu -mcpu x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt -I $LEAN_LLVM_SRC/kernel/json \
  -femit-bin=$R6_OUT/walk_matched.o
```

The R7 capture and check, with the pinned tree at its default path (or
`LEAN_LLVM_SRC` exported), the pinned Zig and C toolchain on `PATH`, and a quiet
host:

```bash
export PIN_ARCHIVE_SHA256=$(awk '$1=="source.archive.sha256"{print $2}' perf/expected/metadata.txt)
bash Zigolean/ReleaseFast/Benchmark/run.sh --preflight
bash Zigolean/ReleaseFast/Benchmark/run.sh --out perf/out/r7-2026-12-05
bash Zigolean/ReleaseFast/Benchmark/checks/verify.sh
```

The wrapper refuses to overwrite an existing capture, so a new capture needs a
new `--out` name.

The Lean side is built and checked with:

```bash
nix develop --offline -c lake build Zigolean.ReleaseFast.Public.Repaired
nix develop --offline -c lake build Zigolean.ReleaseFast.Release.Checks
nix develop --offline -c lake build
```

This record's own consistency check is:

```bash
bash Zigolean/ReleaseFast/Release/checks/release-record.sh
bash Zigolean/ReleaseFast/Release/checks/release-record-contract.sh
bash Zigolean/ReleaseFast/Release/checks/public-bridge-claim.sh
bash Zigolean/ReleaseFast/Release/checks/public-bridge-claim-contract.sh
```

The differential and R7 checks re-derive their own recorded bytes from their
tracked inputs; they cannot recompute a compiled object's hash from prose, and
this record does not claim they do.

## What this is not

- No compiled-object correspondence: no theorem relates the model or the ABI
  argument record to a compiled C object's memory and registers.
- No Zig-lowering theorem: the stock-Zig transcription is pinned by sha256, not
  by a kernel term.
- No adapter-memory relation and no benchmark-entry result: the R7 numbers are
  harness walk-arm measurements, not a Zig-through-public-Lean-entry ratio.
- No equality between R1's recorded build hashes and R6/R7's measured artifacts. R1's recorded walk object `7e10abcf7ed6a56ca6b397ed061f0a5dc3c03e9c09240dcb3ea8cbfa71a203e8` is not identified with any R7 measured walk object or R6/R7 artifact; the measured hashes are harness build observations, not a model relation.
- R1's recorded archive `eb32c62dee2b37df64ac045d16d96124b648a3c324ba87b9d6fb7e4e6deecf89` is likewise not identified with any R6/R7 measured archive or artifact; `r1_r7_objects_differ` is the Lean statement of the walk-object non-identification.
- No claim for a different compiler, target, source revision, or caller
  parameter.
- The public source walk is `pinnedWalk`: it runs the arm-selected body step,
  and its raw U+FDD0 refusal is `noncharBytes_pinnedWalk_aborted`. Compiled
  agreement is recorded through the image/status realization
  (`NativeObjectImage`/`SourceWriteObservation`), not through `walkFull`.
- The public target is the all-input theorem
  `publicTarget_of_realization : NativeObjectRealization → publicTarget`
  under the `NativeObjectRealization` environmental realization, with the
  per-input composition `publicTargetAt_of_releasePremises` in
  `Zigolean/ReleaseFast/Public/Composition.lean` under the one `ReleasePremises`
  field `image`. The trust rows are explicit: `NativeObjectRealization` (the
  returned object equals the source image), `SourceWriteLink` with no supplied
  inhabitant, the assumed `CompilerProgressTransfer`, and `zigCompilerFidelity`; no
  compiled-entry termination theorem is stated. The earlier `ExecutionFacts`
  audit is historical, its universal `clean` and `prefilter` facts refuted by
  `noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and
  `noUniversalPrefilterEvenWithAllocation`.
  The earlier bridge `NativeEntryBridge` is uninhabited
  (`noNativeEntryBridge`), so `publicTarget_of_bridge` is vacuous; that route is
  history, and the failure is in the bridge specification, not the executable.
  The entry contracts are derived from a bridge inhabitant in
  `Public/Entry.lean` and bundled by `BridgeDelivery` in `Public/Delivery.lean`;
  the nine rows remain the pin's external assumptions. The V1 differential and
  the V2 end-to-end numbers are executable observations of the named
  executables, not a proof of the repaired conditional theorem and not a
  benchmark-entry theorem.
- The policy refusal is not identified with the compiled adapter's opaque
  `expose` (`TrustedRow.sourceAbortChannel`); `adapterOut` is the model-side
  rendering.
- No exact-diagnostic claim outside `TokenAligned` through `pinErrorFull`; the
  policy arm's exposure is a separate boundary theorem, not a widening of
  `publicExactRejection`.
