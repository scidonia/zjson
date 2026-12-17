# ReleaseFast public entry — frozen record and stated target

## 1. Header

- **Item**: E1, freeze the public ReleaseFast entry and state its target theorem.
- **Base revision**: `e5d0331404c2da8875d88e5176b828af399b739c`.
- **Depends on**: R8 (`Release/Claim.lean`, `Boundary/Entry.lean`,
  `Boundary/Register.lean`, `Pin/Interface.lean`), consumed and re-exported.
- **Status**: record + stated target; **not a proof**.

The kernel-checked declaration of every fact below is in `Freeze.lean`; the
target and obligation map are in `Target.lean`; `Checks.lean` checks them. This
page cites those declarations and adds no literal the Lean record lacks. R7's
object hashes are **recorded observations, not a model relation**.

## 2. Public entry chain

| Step | Symbol | Lean declaration |
| --- | --- | --- |
| Lean extern | `leanllvm_json_tape_native` (`@[extern]` on `nativeTapeRun`) | `EntryChain.leanExtern`, `frozenEntryChain` |
| C adapter producer | `leanllvm_json_tape_flat_zig` (`FLAT_ENTRY_NAME`; `TAPE_ABI_ZIG=1`) | `EntryChain.producer`, `frozenEntryChain` |
| Scored walk export (nopol) | `leanllvm_json_zig_walk_val_nopol` | `frozenEntryChain.walks`, `frozenEntryChain_symbols` |
| Scored walk export (pol) | `leanllvm_json_zig_walk_val_pol` | `frozenEntryChain.walks`, `frozenEntryChain_symbols` |
| Scored walk export (empty) | `leanllvm_json_zig_walk_empty` | `frozenEntryChain.walks`, `frozenEntryChain_symbols` |

`frozenEntryChain_walks` proves the walk list is `scoredExports.map (·.symbol)`;
`frozenEntryChain_symbols` names it through `entrySymbol`.

## 3. Dispatch

| C guard (`tape_flat.c`) | Lean guard | `dispatchArm` result | Export / config |
| --- | --- | --- | --- |
| `nxp == 0 && !any_hi` | `emptyGuard nxp anyHi` (`nxp = 0 ∧ anyHi = false`) | `.empty` | `leanllvm_json_zig_walk_empty`, `stagedCfgEmpty` |
| `any_hi` | `polGuard nxp anyHi` (`anyHi = true`) | `.pol` | `leanllvm_json_zig_walk_val_pol`, `stagedCfgPol` |
| `nxp != 0 && !any_hi` | `nopolGuard nxp anyHi` (`nxp ≠ 0 ∧ anyHi = false`) | `.nopol` | `leanllvm_json_zig_walk_val_nopol`, `stagedCfgNopol` |

`dispatchArm_empty_iff`, `dispatchArm_pol_iff`, `dispatchArm_nopol_iff` state the
guard equivalences; `dispatchArm_total` states that one of the three arms is
always selected. `frozenDispatch` records the three C guard strings.

The two wrapper rows pass different policy arguments although both recorded
`WalkConfig.policy` values are `true`: `walkNopol` passes `policy = false`
(`nopolPolicyArgument`), `walkPol` passes `cfg.policy = true`
(`polPolicyArgument`). The wrapper argument, not only `cfg.policy`, is the
scored distinction.

## 4. Padding and window geometry

| Fact | Value | Declaration |
| --- | --- | --- |
| Pad before | `3` | `padBefore_eq` |
| Pad after | `128` | `padAfter_eq` |
| Sentinels | `8` | `sentinelCount`, `sentinelCount_eq` |
| Model entry array slots | `(entryArray doc n).length = n + 8` | `entry_array_slots` |
| Readable staged entry slots | `StagedReadable st → st.ep.length = st.n + 8` | `staged_ep_slots` |
| Compiled entry words | `blockCount n * 64 + 8` | `compiledEpSlots` |
| Compiled escape-list words | `blockCount n * 64 + 72` | `compiledXpSlots` |
| Compiled entry-count words | `blockCount n + 8` | `compiledEntSlots` |
| Compiled scratch bytes | `n + 64` | `compiledScratchBytes` |
| Compiled window bytes | `3 + n + 128` | `compiledWindowBytes` |
| Window length | `n ≤ data.length → (paddedWindow data n).length = n + 128` | `window_length` |
| Zero padding | `n ≤ j → j < n + 128 → (paddedWindow data n).getD j 0 = 0` | `window_zero_pad` |
| Document copy | `n ≤ data.length → (paddedWindow data n).take n = data.take n` | `window_document_copy` |
| Staging byte count | `stageBytes n = 520 * blockCount n + 2 * n + 611` | `stageBytes_shape` |

The model's `ep` length (`n + 8`) and the compiled allocation's slot counts
(`blockCount n * 64 + 8`, …) are **two separate facts**. No relation between
them is proved here; the `n + 8 ≤ compiledEpSlots n` readable-range relation is
E2's `Public/Staging.lean` obligation.

## 5. Build and configuration

R1's flag literals are the pin's `scoredWalkFlags`, `scoredCFlags`,
`scoredAdapterFlags` (the pin record). `frozenBuild` records them together with
the staged and walk defines and the default limits.

| Fact | Value | Declaration |
| --- | --- | --- |
| R1 walk flags | `build-obj walk_matched.zig -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json` | `frozenBuild_eq` |
| R1 C flags | `-O3 -march=x86-64-v3 -mpclmul -std=gnu11 -falign-loops=64 -falign-functions=64 -I kernel/json` | `frozenBuild_eq` |
| R1 adapter flags | `-O2 -march=x86-64-v3 -mpclmul -std=gnu11 -I /nix/store/y4gc7as7p7p161wsiq8r33zclw43nff8-lean4-4.35.0/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden -I kernel/json -DTAPE_ABI_ZIG=1` | `frozenBuild_eq` |
| Staged defines (5) | `-DFLAT_INLINE_S1=1`, `-DFLAT_ESCLIST_GATE=1`, `-DFLAT_ASCII_UTF8_SKIP=1`, `-DFLAT_EMIT_AUTO=1`, `-DFLAT_EMPTY_WALK=1` | `frozenBuild_eq`, `frozenBuild_defines` |
| Walk defines (4) | `-DFLAT_VALIDATE_ONLY=1`, `-DFLAT_BODYVAL_TABLE=1`, `-DFLAT_PADDED_BASE=1`, `-DFLAT_FAST_NUM=1` | `frozenBuild_eq`, `frozenBuild_defines` |
| Default limits | `{ maxInput := 1048576, maxDepth := 128, maxTokens := 1048576 }` | `limitsDefault_eq`, `limitsMaxInput`, `limitsMaxDepth`, `limitsMaxTokens` |
| Capacity | `Limits.default.maxTokens = Limits.default.maxInput` | `limitsCapacity` |
| Adapter capacity | `a.cap = a.n` | `adapterCap_eq` |
| ABI selection | `-DTAPE_ABI_ZIG=1` | `abiSelection`, `abiSelection_eq` |
| No runtime fallback | `scoredCallTraceHasFallback = false` | `noRuntimeFallback` |
| Call trace steps | `[.leanEntry, .leanEntry, .externCall, .adapter, .staging, .walkExport]` | `callTraceSteps`, `callTraceSteps_eq` |

## 6. Linked helpers

`helperSymbols` is `Pin.scoredExternSymbols`; `helperSignatureTable` is
`Externs.externDecls.map (fun d => (d.symbol, d.sig))`, with
`helperSignatureTable_length = 5`. Signatures are cited by reference to
`Externs.Basic.externDecls[i].sig`; this record copies no signature.

| Symbol | Signature (by reference) | Callers |
| --- | --- | --- |
| `llzig_string_body` | `externDecls[0].sig` | `walkNopol`, `walkPol` |
| `llzig_gap_recover` | `externDecls[1].sig` | all five entries |
| `llzig_body_scan` | `externDecls[2].sig` | `walkNopol`, `walkPol`, `walkValPol` |
| `llzig_source_offset` | `externDecls[3].sig` | `walkNopol`, `walkPol` |
| `llzig_validate_body` | `externDecls[4].sig` | `walkValNopol`, `walkValPol` |

`helperSymbols_eq` records the five symbol names in the same order.

## 7. R7 binary identity

`r7Fast` is tied by `rfl` to `Release.measuredFast`. These are **recorded
observations, not a model relation**; no theorem relates them to a compiled
object or to the Lean model.

| Object | sha256 |
| --- | --- |
| Walk object | `f49caf2541048affeae6272fc4eee916ea4fb26bf6d745a3c7f95dbe496df9b0` |
| C helpers object | `0fa48adf2fca68066e050529dc4783bbab5a23a3c693bb4d62fc4b550b96c0b5` |
| `tape_flat_zig` object | `f29dea1e4f6c6174da58119be6763c9452338f781c8dc0cc0d43597c5c0a7620` |
| `tape_abi_zig` object | `835de388882db6231802df658fba84160b7de272d0714581252ac7d87412e966` |
| Composite `zig_entry.o` | `fd2c05307241b7a01cae67f02f9f031c29d424ea90f95beded6e5265966ed368` |
| Archive | `9a9f96f5438fb939083193276bd4d58201f9d707e42e280bae2ac101f94a8525` |

Archive composition (`frozenArchiveComposition`): replaced `tape_abi.o`; added
`tape_abi_zig.o`, `tape_flat_zig.o`, `c_helpers.o`, `walk_fast.o`.

R1's recorded identity is **not** R7's: `r1WalkObject_not_r7` states
`scoredBuild.walkObjectSha ≠ r7Fast.walkObject` (`7e10abcf…` ≠ `f49caf25…`), and
`r1Archive_not_r7` states `scoredBuild.archiveSha ≠ r7Fast.archiveZig`
(`eb32c62d…` ≠ `9a9f96f5…`). The R1 flags and R7's measured objects are kept as
separate literals; no rebuild is claimed.

## 8. Target statement

```lean
def publicTargetAt (bs : ByteArray) : Prop :=
  (bs.size ≤ Limits.default.maxInput →
    (nativeOk bs ↔ refOk bs) ∧
    (∀ (t : NativeTape),
      parseBytesNativeTape Limits.default bs = .ok t →
      ∃ (rt : Tape),
        parseBytes Limits.default bs = .ok rt ∧
        rt.input = bs ∧
        t.input = bs ∧
        t.tokens = rt.tokens ∧
        t.count = rt.tokens.length ∧
        t.buffer.size = 16 + 8 * t.count) ∧
    (∀ (e : ParseError), nativeRefuses bs e ↔ refRefuses bs e)) ∧
  (Limits.default.maxInput < bs.size →
    parseBytesNativeTape Limits.default bs = .error .inputTooLong ∧
    parseBytes Limits.default bs = .error .inputTooLong)

def publicTarget : Prop := ∀ (bs : ByteArray), publicTargetAt bs
```

`t.tokens = rt.tokens` binds every packed record, in order, to the reference's
token list; `t.buffer.size = 16 + 8 * t.count` is the packed extent. The refusal
clause is an equality of the two error values, so reason, payload and exposed
offset are the reference's.

The target is conditional on the eight declared assumptions
(`publicTargetAssumptions`):

1. `theoremReferenceSplit`
2. `zigCompilerFidelity`
3. `abiObjectLayout`
4. `nativeDecisionAgreement`
5. `adapterRefusalReplay`
6. `stagingPaddedWindow`
7. `externContracts`
8. `noFallback`

`publicTargetAssumptions_subset` proves each is in `Pin.externalAssumptions`.
`publicTargetStatus` records `"stated; not proved; conditional on
publicTargetAssumptions"`. **Stated; not proved.** The target's truth is not
claimed, and `nativeTapeRun` is an `opaque` extern, so the target is not
executable in Lean.

## 9. Obligation map

`obligationRows` maps every public-theorem obligation to a concrete
contract/Lean anchor, a status, and an owner file (`ObligationOwner.file`).

| id | owner | consumes | status |
| --- | --- | --- | --- |
| `stagingEarlyExits` | `e2Staging` | `Boundary.earlyRefusal`, `Staging.StageRun` | `open` |
| `adapterInputMemory` | `e2Staging` | `Staging.AdapterPre.bytesWf`, `NativeTape.input` | `open` |
| `adapterOutputMemory` | `e3Output` | `NativeTape.buffer`, `recordOffset` | `open` |
| `walkEmpty` | `e2Walk` | `Public.emptyGuard`, `Staging.stagedCfgEmpty`, `Pin.dispatchArm_false_zero`, `Staging.staged_dispatch_empty` | `open` |
| `walkNopol` | `e2Walk` | `Public.nopolGuard`, `Public.nopolPolicyArgument`, `Staging.stagedCfgNopol`, `Pin.dispatchArm_false_pos`, `Staging.staged_dispatch_nopol` | `open` |
| `walkPol` | `e2Walk` | `Public.polGuard`, `Public.polPolicyArgument`, `Staging.stagedCfgPol`, `Pin.dispatchArm_true`, `Staging.staged_dispatch_pol` | `open` |
| `successOutput` | `e3Output` | `Boundary.PublicSuccess` | `open` |
| `refusalDiagnostics` | `e3Output` | `Boundary.publicExactRejection`, `Boundary.AdapterReplay` | `open` |
| `stockCompiler` | `e3Delivery` | `ExternalAssumption.zigCompilerFidelity` | `assumed "RELEASE.md; R7 measured objects"` |
| `abiLayout` | `e3Delivery` | `ExternalAssumption.abiObjectLayout` | `assumed "tape_abi.c header; ParseNative.decodeNativeOut"` |
| `linkedHelpers` | `e3Delivery` | `Externs.externDecls` | `assumed "Externs bodyStatus = trusted; externs check"` |
| `binaryIdentity` | `e3Delivery` | `Release.measuredFast` | `assumed "R7 recorded observations; no model relation"` |
| `noFallback` | `e3Delivery` | `Pin.scoredCallTrace_noFallback` | `assumed "compile-time TAPE_ABI_ZIG; R1 .noFallback"` |

- **8 open** rows (`obligationMap_open_count`): the first eight, owned by
  `e2Staging` (2), `e2Walk` (3), and `e3Output` (3).
- **5 assumed** rows (`obligationMap_assumed_count`), all owned by
  `e3Delivery`.

The owner files (`obligationMap_owner_files_eq`):
`Zigolean/ReleaseFast/Public/Staging.lean`,
`Zigolean/ReleaseFast/Public/Walk.lean`,
`Zigolean/ReleaseFast/Public/Output.lean`,
`Zigolean/ReleaseFast/Public/Delivery.lean`. Only `Freeze.lean`, `Target.lean`,
`Checks.lean` and this page exist in E1; the four owner files are E2/E3 work.

## 10. What this is not

- Not a proof of `publicTarget`.
- No compiled-object relation; R7's hashes are recorded observations, not a
  model relation.
- No Zig-lowering theorem and no staging, adapter, walk, output or delivery
  bridge.
- No claim that the recorded R1 flags reproduce R7's objects or any archive.
- No new `axiom`, no `sorry`, no `native_decide`.
- No edit outside `Zigolean/ReleaseFast/Public/`, and no commit.

## 11. Check

```bash
lake build Zigolean.ReleaseFast.Public.Checks
```

`Checks.lean` `#check`s every declaration above and `publicTarget`, `#print
axioms`es the frozen `rfl`/`decide` theorems plus R8's `releaseClaim` and
`trustedCore`, and `#guard`s the padding, dispatch and reference-side controls.
The build establishes elaboration and the frozen facts; it does not establish
`publicTarget`, which has no proof.
