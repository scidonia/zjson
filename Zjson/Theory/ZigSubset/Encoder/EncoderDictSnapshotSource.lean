/-
Source-level denotations for `DictPairSnapshot` and the full `encodeDictAt`
branch tree in `python/src/zigolean_json_ext.zig`.

The `DictPairSnapshot` slice (including the preceding `SnapshotPair` type) is
pinned by exact text and SHA-256 digest; `encodeDictAt` reuses the existing
exact pin in `CPython.ContainerCapabilitySource`.  The snapshot model follows
the source gates and scopes: split/missing/unknown tables reject before
allocation; the stack/heap threshold and both allocation failures; the
in-order unicode/general scan skipping absent values and keys; the rollback
decrement/free on a count mismatch; success state assignment; and `deinit`'s
pair decrements, heap free, and pointer/count reset that leaves `unicode_keys`
unchanged.  Heap allocation identities, dictionary-table entry memory, and
reference-count word operations remain explicit X3/X4 observations.

The `encodeDictAt` model composes the snapshot capture with the
`PyDict_Copy` fallback, the pair-active `encodeDictPairsWithOptions` /
`encodeDictPairs` routes, and the fallback `encodeIndentedDict` /
`encodeDictWithOptions` / `encodeDict` routes including the indent-only fast
path.  Both defers are modelled on every return path: pair deinit whenever
capture succeeded and copy decref whenever the copy was taken.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.CPython.ContainerCapabilitySource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.CPython

/-! ## Pinned source slice -/

/-- Exact text of `SnapshotPair` and `DictPairSnapshot`
(`python/src/zigolean_json_ext.zig:3274-3366`),
sha256 `11b00e96abcd1a787e303d03441fd52d223b61f2c9efdbf067b159a9df556c42`. -/
def DictPairSnapshotSourceText : String :=
  "const SnapshotPair = struct { key: *PyObject, value: *PyObject };\n" ++
  "\n" ++
  "/// A small fixed-buffer snapshot of a combined dictionary's live entries.\n" ++
  "/// Owns one reference to every captured key and value, so callbacks see the\n" ++
  "/// same members even if the source dictionary later changes.\n" ++
  "const DictPairSnapshot = struct {\n" ++
  "    const inline_cap = 8;\n" ++
  "    stack: [inline_cap]SnapshotPair = undefined,\n" ++
  "    heap: ?*anyopaque = null,\n" ++
  "    pairs: ?[*]SnapshotPair = null,\n" ++
  "    count: usize = 0,\n" ++
  "    unicode_keys: bool = false,\n" ++
  "\n" ++
  "    fn deinit(self: *DictPairSnapshot) void {\n" ++
  "        if (self.pairs) |pairs| {\n" ++
  "            var i: usize = 0;\n" ++
  "            while (i < self.count) : (i += 1) {\n" ++
  "                decRefFast(pairs[i].key);\n" ++
  "                decRefFast(pairs[i].value);\n" ++
  "            }\n" ++
  "        }\n" ++
  "        if (self.heap) |raw| free(raw);\n" ++
  "        self.pairs = null;\n" ++
  "        self.heap = null;\n" ++
  "        self.count = 0;\n" ++
  "    }\n" ++
  "\n" ++
  "    /// Capture the live entries of a combined unicode/general table in\n" ++
  "    /// insertion order.  A split or unknown table returns false so the\n" ++
  "    /// caller keeps the `PyDict_Copy` route.\n" ++
  "    fn collect(self: *DictPairSnapshot, obj: *PyObject) bool {\n" ++
  "        const head: *const PyDictPrefix = @ptrCast(obj);\n" ++
  "        if (head.ma_values != null) return false;\n" ++
  "        const keys = head.ma_keys orelse return false;\n" ++
  "        if (keys.dk_kind != dict_keys_unicode and keys.dk_kind != dict_keys_general) return false;\n" ++
  "        if (keys.dk_log2_index_bytes < 3 or keys.dk_nentries < 0) return false;\n" ++
  "        const used: usize = if (head.ma_used > 0) @intCast(head.ma_used) else 0;\n" ++
  "        if (used == 0) return false;\n" ++
  "        var pairs: [*]SnapshotPair = undefined;\n" ++
  "        if (used <= inline_cap) {\n" ++
  "            pairs = &self.stack;\n" ++
  "        } else {\n" ++
  "            const bytes = std.math.mul(usize, used, @sizeOf(SnapshotPair)) catch return false;\n" ++
  "            const raw = malloc(bytes) orelse return false;\n" ++
  "            self.heap = raw;\n" ++
  "            pairs = @ptrCast(@alignCast(raw));\n" ++
  "        }\n" ++
  "        const indices: [*]u8 = @ptrCast(&keys.dk_indices);\n" ++
  "        const start: [*]u8 = indices +\n" ++
  "            (@as(usize, 1) << @as(u6, @intCast(keys.dk_log2_index_bytes)));\n" ++
  "        const entry_count: usize = @intCast(keys.dk_nentries);\n" ++
  "        var count: usize = 0;\n" ++
  "        if (keys.dk_kind == dict_keys_unicode) {\n" ++
  "            const entries: [*]PyDictUnicodeEntry = @ptrCast(@alignCast(start));\n" ++
  "            var i: usize = 0;\n" ++
  "            while (i < entry_count and count < used) : (i += 1) {\n" ++
  "                const value = entries[i].me_value orelse continue;\n" ++
  "                const key = entries[i].me_key orelse continue;\n" ++
  "                incRefFast(key);\n" ++
  "                incRefFast(value);\n" ++
  "                pairs[count] = .{ .key = key, .value = value };\n" ++
  "                count += 1;\n" ++
  "            }\n" ++
  "        } else {\n" ++
  "            const entries: [*]PyDictKeyEntry = @ptrCast(@alignCast(start));\n" ++
  "            var i: usize = 0;\n" ++
  "            while (i < entry_count and count < used) : (i += 1) {\n" ++
  "                const value = entries[i].me_value orelse continue;\n" ++
  "                const key = entries[i].me_key orelse continue;\n" ++
  "                incRefFast(key);\n" ++
  "                incRefFast(value);\n" ++
  "                pairs[count] = .{ .key = key, .value = value };\n" ++
  "                count += 1;\n" ++
  "            }\n" ++
  "        }\n" ++
  "        if (count != used) {\n" ++
  "            var i: usize = 0;\n" ++
  "            while (i < count) : (i += 1) {\n" ++
  "                decRefFast(pairs[i].key);\n" ++
  "                decRefFast(pairs[i].value);\n" ++
  "            }\n" ++
  "            if (self.heap) |raw| {\n" ++
  "                free(raw);\n" ++
  "                self.heap = null;\n" ++
  "            }\n" ++
  "            return false;\n" ++
  "        }\n" ++
  "        self.pairs = pairs;\n" ++
  "        self.count = count;\n" ++
  "        self.unicode_keys = keys.dk_kind == dict_keys_unicode;\n" ++
  "        return true;\n" ++
  "    }\n" ++
  "};\n"

def DictPairSnapshotSha256 : String :=
  "11b00e96abcd1a787e303d03441fd52d223b61f2c9efdbf067b159a9df556c42"

theorem DictPairSnapshot_pin_shape :
    DictPairSnapshotSha256.length = 64 := by decide

theorem encodeDictAt_full_pin_shape :
    Zjson.CPython.encodeDictAtSha256.length = 64 := by decide

/-! ## DictPairSnapshot model -/

/-- One combined-table entry observation. -/
structure PairEntryObs where
  key : Option Nat
  value : Option Nat
deriving Repr, DecidableEq

/-- Abstract observations for `DictPairSnapshot.collect`. -/
structure DictPairSnapshotObs where
  maValuesPresent : Bool
  keysPresent : Bool
  kind : Nat
  log2IndexBytes : Nat
  nentries : Int
  maUsed : Int
  heapMulOk : Bool
  heapMallocOk : Bool
  heapId : Nat
  entryAt : Nat → PairEntryObs

/-- One captured key/value pair.  Lists of these record the source's paired
key-then-value reference operations in capture order. -/
structure SnapshotPairRef where
  key : Nat
  value : Nat
deriving Repr, DecidableEq

/-- Abstract `DictPairSnapshot` state. -/
structure DictPairSnapshotState where
  pairsPresent : Bool
  pairs : List SnapshotPairRef
  count : Nat
  unicodeKeys : Bool
  heapPresent : Bool
  heapPtr : Option Nat
deriving Repr, DecidableEq

/-- Observable result of `DictPairSnapshot.collect`, including capture and
rollback reference operations and heap cleanup. -/
structure DictPairSnapshotCollectOutcome where
  ok : Bool
  state : DictPairSnapshotState
  used : Nat
  incRefs : List SnapshotPairRef
  rollbackDecRefs : List SnapshotPairRef
  heapAllocated : Bool
  heapFreedOnRollback : Bool
deriving Repr, DecidableEq

/-- Observable result of `DictPairSnapshot.deinit`. -/
structure DictPairSnapshotDeinitOutcome where
  state : DictPairSnapshotState
  decRefs : List SnapshotPairRef
  heapFreed : Bool
deriving Repr, DecidableEq

private def dictSnapshotEntries (o : DictPairSnapshotObs) : List PairEntryObs :=
  (List.range o.nentries.toNat).map o.entryAt

private def dictSnapshotScan : Nat → List PairEntryObs → List SnapshotPairRef
  | 0, _ => []
  | _ + 1, [] => []
  | remaining + 1, e :: rest =>
      match e.value, e.key with
      | some v, some k =>
          { key := k, value := v } :: dictSnapshotScan remaining rest
      | _, _ => dictSnapshotScan (remaining + 1) rest

private def dictSnapshotFail (st : DictPairSnapshotState) (used : Nat) :
    DictPairSnapshotCollectOutcome :=
  { ok := false, state := st, used := used, incRefs := [],
    rollbackDecRefs := [], heapAllocated := false,
    heapFreedOnRollback := false }

/-- Exact branch model of `DictPairSnapshot.collect`. -/
def dictPairSnapshotCollectSource (o : DictPairSnapshotObs)
    (st : DictPairSnapshotState) : DictPairSnapshotCollectOutcome :=
  let used : Nat := if o.maUsed > 0 then o.maUsed.toNat else 0
  if o.maValuesPresent then dictSnapshotFail st used
  else if o.keysPresent = false then dictSnapshotFail st used
  else if o.kind ≠ dictKeysUnicode ∧ o.kind ≠ dictKeysGeneral then
    dictSnapshotFail st used
  else if o.log2IndexBytes < 3 ∨ o.nentries < 0 then dictSnapshotFail st used
  else if used = 0 then dictSnapshotFail st used
  else if used ≤ 8 then
    let captured := dictSnapshotScan used (dictSnapshotEntries o)
    if captured.length ≠ used then
      { ok := false,
        state := { st with heapPresent := false, heapPtr := none },
        used := used, incRefs := captured, rollbackDecRefs := captured,
        heapAllocated := false, heapFreedOnRollback := st.heapPresent }
    else
      { ok := true,
        state := { st with pairsPresent := true, pairs := captured, count := captured.length, unicodeKeys := o.kind = dictKeysUnicode },
        used := used, incRefs := captured, rollbackDecRefs := [],
        heapAllocated := false, heapFreedOnRollback := false }
  else if o.heapMulOk = false ∨ o.heapMallocOk = false then
    dictSnapshotFail st used
  else
    let captured := dictSnapshotScan used (dictSnapshotEntries o)
    if captured.length ≠ used then
      { ok := false,
        state := { st with heapPresent := false, heapPtr := none },
        used := used, incRefs := captured, rollbackDecRefs := captured,
        heapAllocated := true, heapFreedOnRollback := true }
    else
      { ok := true,
        state := { st with pairsPresent := true, pairs := captured, count := captured.length, unicodeKeys := o.kind = dictKeysUnicode, heapPresent := true, heapPtr := some o.heapId },
        used := used, incRefs := captured, rollbackDecRefs := [],
        heapAllocated := true, heapFreedOnRollback := false }

/-- Exact branch model of `DictPairSnapshot.deinit`. -/
def dictPairSnapshotDeinitSource (st : DictPairSnapshotState) :
    DictPairSnapshotDeinitOutcome :=
  let decRefs := if st.pairsPresent then st.pairs.take st.count else []
  { state := { pairsPresent := false, pairs := [], count := 0,
               unicodeKeys := st.unicodeKeys, heapPresent := false,
               heapPtr := none },
    decRefs := decRefs, heapFreed := st.heapPresent }

theorem dictPairSnapshot_collect_source_denotation
    (o : DictPairSnapshotObs) (st : DictPairSnapshotState) :
    dictPairSnapshotCollectSource o st =
      (let used : Nat := if o.maUsed > 0 then o.maUsed.toNat else 0
       if o.maValuesPresent then dictSnapshotFail st used
       else if o.keysPresent = false then dictSnapshotFail st used
       else if o.kind ≠ dictKeysUnicode ∧ o.kind ≠ dictKeysGeneral then
         dictSnapshotFail st used
       else if o.log2IndexBytes < 3 ∨ o.nentries < 0 then
         dictSnapshotFail st used
       else if used = 0 then dictSnapshotFail st used
       else if used ≤ 8 then
         let captured := dictSnapshotScan used (dictSnapshotEntries o)
         if captured.length ≠ used then
           { ok := false,
             state := { st with heapPresent := false, heapPtr := none },
             used := used, incRefs := captured,
             rollbackDecRefs := captured, heapAllocated := false,
             heapFreedOnRollback := st.heapPresent }
         else
           { ok := true,
             state := { st with pairsPresent := true, pairs := captured, count := captured.length, unicodeKeys := o.kind = dictKeysUnicode },
             used := used, incRefs := captured, rollbackDecRefs := [],
             heapAllocated := false, heapFreedOnRollback := false }
       else if o.heapMulOk = false ∨ o.heapMallocOk = false then
         dictSnapshotFail st used
       else
         let captured := dictSnapshotScan used (dictSnapshotEntries o)
         if captured.length ≠ used then
           { ok := false,
             state := { st with heapPresent := false, heapPtr := none },
             used := used, incRefs := captured,
             rollbackDecRefs := captured, heapAllocated := true,
             heapFreedOnRollback := true }
         else
           { ok := true,
             state := { st with pairsPresent := true, pairs := captured, count := captured.length, unicodeKeys := o.kind = dictKeysUnicode, heapPresent := true, heapPtr := some o.heapId },
             used := used, incRefs := captured, rollbackDecRefs := [],
             heapAllocated := true, heapFreedOnRollback := false }) := by
  rfl

theorem dictPairSnapshot_collect_success_invariants
    (o : DictPairSnapshotObs) (st : DictPairSnapshotState)
    (hok : (dictPairSnapshotCollectSource o st).ok = true) :
    let r := dictPairSnapshotCollectSource o st
    r.state.pairsPresent = true ∧ r.state.pairs = r.incRefs ∧
      r.state.count = r.used ∧ r.rollbackDecRefs = [] ∧
      r.heapFreedOnRollback = false := by
  unfold dictPairSnapshotCollectSource at hok ⊢
  dsimp only at hok ⊢
  generalize hused : (if o.maUsed > 0 then o.maUsed.toNat else 0) = used at hok ⊢
  by_cases h1 : o.maValuesPresent = true
  · simp [h1, dictSnapshotFail] at hok
  · simp only [h1] at hok ⊢
    by_cases h2 : o.keysPresent = false
    · simp [h2, dictSnapshotFail] at hok
    · simp only [h2] at hok ⊢
      by_cases h3 : o.kind ≠ dictKeysUnicode ∧ o.kind ≠ dictKeysGeneral
      · simp [h3, dictSnapshotFail] at hok
      · simp only [h3] at hok ⊢
        by_cases h4 : o.log2IndexBytes < 3 ∨ o.nentries < 0
        · simp [h4, dictSnapshotFail] at hok
        · simp only [h4] at hok ⊢
          by_cases h5 : used = 0
          · simp [h5, dictSnapshotFail] at hok
          · simp only [h5] at hok ⊢
            by_cases h6 : used ≤ 8
            · simp only [h6] at hok ⊢
              by_cases h7 : (dictSnapshotScan used (dictSnapshotEntries o)).length ≠ used
              · simp [h7] at hok
              · have heq : (dictSnapshotScan used (dictSnapshotEntries o)).length = used := by omega
                simp [heq, dictSnapshotFail]
            · simp only [h6] at hok ⊢
              by_cases h8 : o.heapMulOk = false ∨ o.heapMallocOk = false
              · simp [h8, dictSnapshotFail] at hok
              · simp only [h8] at hok ⊢
                by_cases h9 : (dictSnapshotScan used (dictSnapshotEntries o)).length ≠ used
                · simp [h9] at hok
                · have heq : (dictSnapshotScan used (dictSnapshotEntries o)).length = used := by omega
                  simp [heq, dictSnapshotFail]

theorem dictPairSnapshot_collect_failure_cleanup
    (o : DictPairSnapshotObs) (st : DictPairSnapshotState)
    (hfail : (dictPairSnapshotCollectSource o st).ok = false) :
    let r := dictPairSnapshotCollectSource o st
    r.rollbackDecRefs = r.incRefs ∧
      (r.heapFreedOnRollback = true → r.state.heapPresent = false) := by
  unfold dictPairSnapshotCollectSource at hfail ⊢
  dsimp only at hfail ⊢
  generalize hused : (if o.maUsed > 0 then o.maUsed.toNat else 0) = used at hfail ⊢
  by_cases h1 : o.maValuesPresent = true
  · simp [h1, dictSnapshotFail]
  · simp only [h1] at hfail ⊢
    by_cases h2 : o.keysPresent = false
    · simp [h2, dictSnapshotFail]
    · simp only [h2] at hfail ⊢
      by_cases h3 : o.kind ≠ dictKeysUnicode ∧ o.kind ≠ dictKeysGeneral
      · simp [h3, dictSnapshotFail]
      · simp only [h3] at hfail ⊢
        by_cases h4 : o.log2IndexBytes < 3 ∨ o.nentries < 0
        · simp [h4, dictSnapshotFail]
        · simp only [h4] at hfail ⊢
          by_cases h5 : used = 0
          · simp [h5, dictSnapshotFail]
          · simp only [h5] at hfail ⊢
            by_cases h6 : used ≤ 8
            · simp only [h6] at hfail ⊢
              by_cases h7 : (dictSnapshotScan used (dictSnapshotEntries o)).length ≠ used
              · simp [h7, dictSnapshotFail]
              · simp [h7, dictSnapshotFail] at hfail
            · simp only [h6] at hfail ⊢
              by_cases h8 : o.heapMulOk = false ∨ o.heapMallocOk = false
              · simp [h8, dictSnapshotFail]
              · simp only [h8] at hfail ⊢
                by_cases h9 : (dictSnapshotScan used (dictSnapshotEntries o)).length ≠ used
                · simp [h9, dictSnapshotFail]
                · simp [h9, dictSnapshotFail] at hfail

theorem dictPairSnapshot_deinit_source_denotation
    (st : DictPairSnapshotState) :
    dictPairSnapshotDeinitSource st =
      { state := { pairsPresent := false, pairs := [], count := 0,
                   unicodeKeys := st.unicodeKeys, heapPresent := false,
                   heapPtr := none },
        decRefs := if st.pairsPresent then st.pairs.take st.count else [],
        heapFreed := st.heapPresent } := by
  rfl

/-! ## Full `encodeDictAt` branch model -/

/-- The source's fallback body selection retained from the existing
`ContainerCapabilitySource` model. -/
inductive DictAtRoute
  | pairOptions | pairPlain | indentFast | dictWithOptions | plainDict
deriving Repr, DecidableEq

/-- Observations for the full `encodeDictAt` branch tree. -/
structure DictAtFullObs where
  modeOptions : Bool
  capable : Bool
  snapshotNeeded : Bool
  pairObs : DictPairSnapshotObs
  pairInitial : DictPairSnapshotState
  copyOk : Bool
  used : Nat
  reserve : Nat → Except SourceError Unit
  sortKeys : Bool
  nonStrKeys : Bool
  indent2 : Bool
  pairOptionsOutcome : Nat → Bool → Except SourceError Unit
  pairPlainOutcome : Bool → Nat → Except SourceError Unit
  indentFastBegin : Except SourceError Unit
  indentFastBody : BodySelection → Except SourceError Unit
  dictWithOptionsOutcome : BodySelection → Except SourceError Unit
  plainDictOutcome : BodySelection → Except SourceError Unit

/-- Observable result of the full `encodeDictAt` branch tree. -/
structure DictAtFullOutcome where
  result : Except SourceError Unit
  pairCaptureAttempted : Bool
  pairCaptured : Bool
  pairDeinitInvoked : Bool
  copyAttempted : Bool
  copyTaken : Bool
  copyDecrefInvoked : Bool
  reserveCalled : Bool
  route : Option DictAtRoute
  sourceSelection : BodySelection
  beginIndentCalled : Bool
  pairCollect : Option DictPairSnapshotCollectOutcome
  pairDeinit : Option DictPairSnapshotDeinitOutcome
deriving Repr

private def dictAtOutcome (o : DictAtFullObs) (result : Except SourceError Unit)
    (pairCaptureAttempted pairCaptured copyAttempted copyTaken
      reserveCalled : Bool)
    (route : Option DictAtRoute) (sourceSelection : BodySelection)
    (beginIndentCalled : Bool)
    (pairCollect : Option DictPairSnapshotCollectOutcome)
    (pairDeinit : Option DictPairSnapshotDeinitOutcome) : DictAtFullOutcome :=
  { result := result,
    pairCaptureAttempted := pairCaptureAttempted,
    pairCaptured := pairCaptured,
    pairDeinitInvoked := pairCaptured,
    copyAttempted := copyAttempted,
    copyTaken := copyTaken,
    copyDecrefInvoked := copyTaken,
    reserveCalled := reserveCalled,
    route := route,
    sourceSelection := sourceSelection,
    beginIndentCalled := beginIndentCalled,
    pairCollect := pairCollect,
    pairDeinit := pairDeinit }

private def dictAtOptionsCond (o : DictAtFullObs) : Bool :=
  o.modeOptions && (o.sortKeys || o.nonStrKeys || o.indent2)

private def dictAtIndentFastCond (o : DictAtFullObs) : Bool :=
  o.indent2 && !o.sortKeys && !o.nonStrKeys

private def dictAtFallbackOutcome (o : DictAtFullObs)
    (pairCaptureAttempted pairCaptured : Bool)
    (pairCollect : Option DictPairSnapshotCollectOutcome)
    (pairDeinit : Option DictPairSnapshotDeinitOutcome)
    (copyAttempted copyTaken : Bool) : DictAtFullOutcome :=
  let sourceSel := if copyTaken then BodySelection.snapshot else BodySelection.original
  match o.reserve o.used with
  | .error e =>
      dictAtOutcome o (.error e) pairCaptureAttempted pairCaptured
        copyAttempted copyTaken true none sourceSel false pairCollect pairDeinit
  | .ok () =>
      if dictAtOptionsCond o then
        if dictAtIndentFastCond o then
          match o.indentFastBegin with
          | .error e =>
              dictAtOutcome o (.error e) pairCaptureAttempted pairCaptured
                copyAttempted copyTaken true (some .indentFast) sourceSel true
                pairCollect pairDeinit
          | .ok () =>
              dictAtOutcome o (o.indentFastBody sourceSel) pairCaptureAttempted
                pairCaptured copyAttempted copyTaken true (some .indentFast)
                sourceSel true pairCollect pairDeinit
        else
          dictAtOutcome o (o.dictWithOptionsOutcome sourceSel)
            pairCaptureAttempted pairCaptured copyAttempted copyTaken true
            (some .dictWithOptions) sourceSel false pairCollect pairDeinit
      else
        dictAtOutcome o (o.plainDictOutcome sourceSel) pairCaptureAttempted
          pairCaptured copyAttempted copyTaken true (some .plainDict)
          sourceSel false pairCollect pairDeinit

private def dictAtPairOutcome (o : DictAtFullObs)
    (collect : DictPairSnapshotCollectOutcome)
    (deinit : DictPairSnapshotDeinitOutcome) : DictAtFullOutcome :=
  match o.reserve o.used with
  | .error e =>
      dictAtOutcome o (.error e) true true false false true none
        BodySelection.original false (some collect) (some deinit)
  | .ok () =>
      if o.modeOptions && (o.sortKeys || o.nonStrKeys || o.indent2) then
        dictAtOutcome o
          (o.pairOptionsOutcome collect.state.count collect.state.unicodeKeys)
          true true false false true (some .pairOptions)
          BodySelection.original false (some collect) (some deinit)
      else
        dictAtOutcome o
          (o.pairPlainOutcome o.modeOptions collect.state.count)
          true true false false true (some .pairPlain)
          BodySelection.original false (some collect) (some deinit)

/-- Exact branch model of the full `encodeDictAt`. -/
def encodeDictAtFullSource (o : DictAtFullObs) : DictAtFullOutcome :=
  if o.capable && o.snapshotNeeded then
    let collect := dictPairSnapshotCollectSource o.pairObs o.pairInitial
    let deinit := dictPairSnapshotDeinitSource collect.state
    if collect.ok then
      if collect.state.pairsPresent then
        dictAtPairOutcome o collect deinit
      else
        dictAtFallbackOutcome o true true (some collect) (some deinit)
          false false
    else
      if o.copyOk then
        dictAtFallbackOutcome o true false (some collect) none true true
      else
        dictAtOutcome o (.error .pyFailure) true false true false false none
          BodySelection.original false (some collect) none
  else
    dictAtFallbackOutcome o false false none none false false

theorem encodeDictAtFull_source_denotation (o : DictAtFullObs) :
    encodeDictAtFullSource o =
      (if o.capable && o.snapshotNeeded then
         let collect := dictPairSnapshotCollectSource o.pairObs o.pairInitial
         let deinit := dictPairSnapshotDeinitSource collect.state
         if collect.ok then
           if collect.state.pairsPresent then
             dictAtPairOutcome o collect deinit
           else
             dictAtFallbackOutcome o true true (some collect) (some deinit)
               false false
         else
           if o.copyOk then
             dictAtFallbackOutcome o true false (some collect) none true true
           else
             dictAtOutcome o (.error .pyFailure) true false true false false
               none BodySelection.original false (some collect) none
       else
         dictAtFallbackOutcome o false false none none false false) := by
  rfl

private theorem dictAtOutcome_invariants (o : DictAtFullObs)
    (result : Except SourceError Unit)
    (pca pc ca ct rc : Bool) (route : Option DictAtRoute)
    (sel : BodySelection) (bi : Bool)
    (pcx : Option DictPairSnapshotCollectOutcome)
    (pdx : Option DictPairSnapshotDeinitOutcome) :
    let r := dictAtOutcome o result pca pc ca ct rc route sel bi pcx pdx
    r.pairCaptured = pc ∧ r.pairDeinitInvoked = pc ∧
      r.copyTaken = ct ∧ r.copyDecrefInvoked = ct ∧
      r.pairDeinit = pdx := by
  simp [dictAtOutcome]

private theorem dictAtPairOutcome_invariants (o : DictAtFullObs)
    (collect : DictPairSnapshotCollectOutcome)
    (deinit : DictPairSnapshotDeinitOutcome) :
    let r := dictAtPairOutcome o collect deinit
    r.pairCaptured = true ∧ r.pairDeinitInvoked = true ∧
      r.copyTaken = false ∧ r.copyDecrefInvoked = false ∧
      r.pairDeinit = some deinit := by
  unfold dictAtPairOutcome
  cases h : o.reserve o.used with
  | error e =>
      unfold dictAtOutcome
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | ok _ =>
      dsimp only
      by_cases hopt : (o.modeOptions && (o.sortKeys || o.nonStrKeys || o.indent2)) = true
      · rw [if_pos hopt]
        unfold dictAtOutcome
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [if_neg hopt]
        unfold dictAtOutcome
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem dictAtFallbackOutcome_invariants (o : DictAtFullObs)
    (pca pc ca ct : Bool)
    (pcx : Option DictPairSnapshotCollectOutcome)
    (pdx : Option DictPairSnapshotDeinitOutcome)
    (hpc : pc = true → pdx.isSome = true) :
    let r := dictAtFallbackOutcome o pca pc pcx pdx ca ct
    r.pairCaptured = pc ∧ r.pairDeinitInvoked = pc ∧
      r.copyTaken = ct ∧ r.copyDecrefInvoked = ct ∧
      (r.pairCaptured = true → r.pairDeinit.isSome = true) := by
  unfold dictAtFallbackOutcome
  cases h : o.reserve o.used with
  | error e =>
      unfold dictAtOutcome
      exact ⟨rfl, rfl, rfl, rfl, hpc⟩
  | ok _ =>
      dsimp only
      by_cases hopt : dictAtOptionsCond o = true
      · rw [if_pos hopt]
        by_cases hind : dictAtIndentFastCond o = true
        · rw [if_pos hind]
          cases hb : o.indentFastBegin with
          | error e =>
              unfold dictAtOutcome
              exact ⟨rfl, rfl, rfl, rfl, hpc⟩
          | ok _ =>
              unfold dictAtOutcome
              exact ⟨rfl, rfl, rfl, rfl, hpc⟩
        · rw [if_neg hind]
          unfold dictAtOutcome
          exact ⟨rfl, rfl, rfl, rfl, hpc⟩
      · rw [if_neg hopt]
        unfold dictAtOutcome
        exact ⟨rfl, rfl, rfl, rfl, hpc⟩

theorem encodeDictAtFull_cleanup (o : DictAtFullObs) :
    (encodeDictAtFullSource o).pairDeinitInvoked =
      (encodeDictAtFullSource o).pairCaptured ∧
      (encodeDictAtFullSource o).copyDecrefInvoked =
        (encodeDictAtFullSource o).copyTaken ∧
      ((encodeDictAtFullSource o).pairCaptured = true →
        ((encodeDictAtFullSource o).pairDeinit).isSome = true) := by
  unfold encodeDictAtFullSource
  dsimp only
  by_cases hcap : (o.capable && o.snapshotNeeded) = true
  · simp only [if_pos hcap]
    by_cases hok : (dictPairSnapshotCollectSource o.pairObs o.pairInitial).ok = true
    · simp only [if_pos hok]
      by_cases hpp : (dictPairSnapshotCollectSource o.pairObs o.pairInitial).state.pairsPresent = true
      · simp only [if_pos hpp]
        have hv := dictAtPairOutcome_invariants o
          (dictPairSnapshotCollectSource o.pairObs o.pairInitial)
          (dictPairSnapshotDeinitSource
            (dictPairSnapshotCollectSource o.pairObs o.pairInitial).state)
        simp [hv]
      · simp only [if_neg hpp]
        have hv := dictAtFallbackOutcome_invariants o true true false false
          (some (dictPairSnapshotCollectSource o.pairObs o.pairInitial))
          (some (dictPairSnapshotDeinitSource
            (dictPairSnapshotCollectSource o.pairObs o.pairInitial).state))
          (by simp)
        simp [hv]
    · simp only [if_neg hok]
      by_cases hcopy : o.copyOk = true
      · simp only [if_pos hcopy]
        have hv := dictAtFallbackOutcome_invariants o true false true true
          (some (dictPairSnapshotCollectSource o.pairObs o.pairInitial)) none
          (by simp)
        simp [hv]
      · simp only [if_neg hcopy]
        simp [dictAtOutcome]
  · simp only [if_neg hcap]
    have hv := dictAtFallbackOutcome_invariants o false false false false none none
      (by simp)
    simp [hv]

theorem encodeDictAtFull_copy_failure (o : DictAtFullObs)
    (hcap : o.capable = true) (hneed : o.snapshotNeeded = true)
    (hcollect : (dictPairSnapshotCollectSource o.pairObs o.pairInitial).ok = false)
    (hcopy : o.copyOk = false) :
    (encodeDictAtFullSource o).result = .error .pyFailure ∧
      (encodeDictAtFullSource o).pairCaptureAttempted = true ∧
      (encodeDictAtFullSource o).pairCaptured = false ∧
      (encodeDictAtFullSource o).pairDeinitInvoked = false ∧
      (encodeDictAtFullSource o).copyAttempted = true ∧
      (encodeDictAtFullSource o).copyTaken = false ∧
      (encodeDictAtFullSource o).copyDecrefInvoked = false ∧
      (encodeDictAtFullSource o).reserveCalled = false ∧
      (encodeDictAtFullSource o).route = none ∧
      (encodeDictAtFullSource o).beginIndentCalled = false := by
  unfold encodeDictAtFullSource
  simp [hcap, hneed, hcollect, hcopy, dictAtOutcome]

theorem dictAtFallback_indentFast_route (o : DictAtFullObs)
    (pairCaptureAttempted pairCaptured copyAttempted copyTaken : Bool)
    (pairCollect : Option DictPairSnapshotCollectOutcome)
    (pairDeinit : Option DictPairSnapshotDeinitOutcome)
    (hoptions : o.modeOptions = true ∧
      (o.sortKeys = true ∨ o.nonStrKeys = true ∨ o.indent2 = true))
    (hindent : o.indent2 = true ∧ o.sortKeys = false ∧ o.nonStrKeys = false)
    (hres : o.reserve o.used = .ok ())
    (hbeg : o.indentFastBegin = .ok ()) :
    let r := dictAtFallbackOutcome o pairCaptureAttempted pairCaptured
      pairCollect pairDeinit copyAttempted copyTaken
    r.route = some .indentFast ∧ r.beginIndentCalled = true ∧
      r.reserveCalled = true ∧
      r.sourceSelection =
        (if copyTaken then BodySelection.snapshot else BodySelection.original) ∧
      r.result = o.indentFastBody
        (if copyTaken then BodySelection.snapshot else BodySelection.original) := by
  unfold dictAtFallbackOutcome dictAtOutcome
  rw [hres]
  have hopt : dictAtOptionsCond o = true := by
    rcases hoptions with ⟨hm, ho⟩
    rcases ho with hs | hn | hi
    · simp [dictAtOptionsCond, hm, hs]
    · simp [dictAtOptionsCond, hm, hn]
    · simp [dictAtOptionsCond, hm, hi]
  have hind : dictAtIndentFastCond o = true := by
    rcases hindent with ⟨hi, hs, hn⟩
    simp [dictAtIndentFastCond, hi, hs, hn]
  simp [hopt, hind, hbeg]

theorem encodeDictAtFull_indentFast_route (o : DictAtFullObs)
    (hnoSnap : ¬ (o.capable ∧ o.snapshotNeeded))
    (hoptions : o.modeOptions = true ∧
      (o.sortKeys = true ∨ o.nonStrKeys = true ∨ o.indent2 = true))
    (hindent : o.indent2 = true ∧ o.sortKeys = false ∧ o.nonStrKeys = false)
    (hres : o.reserve o.used = .ok ())
    (hbeg : o.indentFastBegin = .ok ()) :
    (encodeDictAtFullSource o).route = some .indentFast ∧
      (encodeDictAtFullSource o).beginIndentCalled = true ∧
      (encodeDictAtFullSource o).reserveCalled = true ∧
      (encodeDictAtFullSource o).sourceSelection = BodySelection.original ∧
      (encodeDictAtFullSource o).result =
        o.indentFastBody BodySelection.original := by
  have hbool : (o.capable && o.snapshotNeeded) = false := by
    cases hc : o.capable <;> cases hn : o.snapshotNeeded <;> simp_all
  have hfallback := dictAtFallback_indentFast_route o false false false false
    none none hoptions hindent hres hbeg
  unfold encodeDictAtFullSource
  simp only [hbool, if_false]
  simpa using hfallback

/-! ## Non-vacuity witnesses -/

private def okSlots : Nat → Except SourceError Unit := fun _ => .ok ()

private theorem snapshot_range_2 : List.range 2 = [0, 1] := by decide

private theorem snapshot_range_0 : List.range 0 = [] := by decide

private def emptySnapshotState : DictPairSnapshotState :=
  { pairsPresent := false, pairs := [], count := 0, unicodeKeys := false,
    heapPresent := false, heapPtr := none }

private def witnessPairObs : DictPairSnapshotObs :=
  { maValuesPresent := false, keysPresent := true, kind := dictKeysUnicode,
    log2IndexBytes := 3, nentries := 2, maUsed := 2,
    heapMulOk := true, heapMallocOk := true, heapId := 21,
    entryAt := fun i =>
      if i = 0 then { key := some 1, value := some 10 }
      else { key := some 2, value := some 20 } }

private def failingPairObs : DictPairSnapshotObs :=
  { maValuesPresent := true, keysPresent := true, kind := dictKeysUnicode,
    log2IndexBytes := 3, nentries := 0, maUsed := 0,
    heapMulOk := true, heapMallocOk := true, heapId := 22,
    entryAt := fun _ => { key := none, value := none } }

theorem witness_dictPairSnapshot :
    let r := dictPairSnapshotCollectSource witnessPairObs emptySnapshotState
    r.ok = true ∧ r.used = 2 ∧ r.incRefs = [{ key := 1, value := 10 },
      { key := 2, value := 20 }] ∧ r.rollbackDecRefs = [] ∧
      r.heapAllocated = false ∧ r.heapFreedOnRollback = false ∧
      r.state.pairsPresent = true ∧ r.state.count = 2 ∧
      r.state.unicodeKeys = true ∧ r.state.heapPresent = false ∧
      (dictPairSnapshotCollectSource failingPairObs emptySnapshotState).ok = false ∧
      (dictPairSnapshotCollectSource failingPairObs emptySnapshotState).incRefs = [] ∧
      (dictPairSnapshotCollectSource failingPairObs emptySnapshotState).heapAllocated =
        false ∧
      let deinit := dictPairSnapshotDeinitSource
        { pairsPresent := true,
          pairs := [{ key := 1, value := 10 }, { key := 2, value := 20 }],
          count := 2, unicodeKeys := true, heapPresent := true,
          heapPtr := some 21 }
      deinit.decRefs = [{ key := 1, value := 10 }, { key := 2, value := 20 }] ∧
        deinit.heapFreed = true ∧ deinit.state.pairsPresent = false ∧
        deinit.state.count = 0 ∧ deinit.state.unicodeKeys = true ∧
        deinit.state.heapPresent = false := by
  dsimp only
  simp [dictPairSnapshotCollectSource, dictPairSnapshotDeinitSource,
    dictSnapshotEntries, dictSnapshotScan, dictSnapshotFail, witnessPairObs,
    failingPairObs, emptySnapshotState, snapshot_range_2, snapshot_range_0]

theorem witness_encodeDictAtFull :
    let base : DictAtFullObs :=
      { modeOptions := false, capable := true, snapshotNeeded := true,
        pairObs := witnessPairObs, pairInitial := emptySnapshotState,
        copyOk := true, used := 2, reserve := okSlots, sortKeys := false,
        nonStrKeys := false, indent2 := false,
        pairOptionsOutcome := fun _ _ => .ok (),
        pairPlainOutcome := fun _ _ => .ok (),
        indentFastBegin := .ok (), indentFastBody := fun _ => .ok (),
        dictWithOptionsOutcome := fun _ => .ok (),
        plainDictOutcome := fun _ => .ok () }
    let sortBase := { base with modeOptions := true, sortKeys := true }
    let copyBase := { base with pairObs := failingPairObs, modeOptions := true, indent2 := true }
    let copyFail := { base with pairObs := failingPairObs, copyOk := false }
    let reserveFail := { base with reserve := fun _ => .error .noMemory }
    (encodeDictAtFullSource base).pairCaptured = true ∧
      (encodeDictAtFullSource base).route = some .pairPlain ∧
      (encodeDictAtFullSource base).reserveCalled = true ∧
      (encodeDictAtFullSource base).pairDeinitInvoked = true ∧
      (encodeDictAtFullSource base).copyTaken = false ∧
      (encodeDictAtFullSource base).result = .ok () ∧
      (encodeDictAtFullSource sortBase).route = some .pairOptions ∧
      (encodeDictAtFullSource sortBase).result = .ok () ∧
      (encodeDictAtFullSource copyBase).route = some .indentFast ∧
      (encodeDictAtFullSource copyBase).sourceSelection = BodySelection.snapshot ∧
      (encodeDictAtFullSource copyBase).copyTaken = true ∧
      (encodeDictAtFullSource copyBase).copyDecrefInvoked = true ∧
      (encodeDictAtFullSource copyBase).beginIndentCalled = true ∧
      (encodeDictAtFullSource copyBase).result = .ok () ∧
      (encodeDictAtFullSource copyFail).result = .error .pyFailure ∧
      (encodeDictAtFullSource copyFail).reserveCalled = false ∧
      (encodeDictAtFullSource reserveFail).result = .error .noMemory ∧
      (encodeDictAtFullSource reserveFail).pairDeinitInvoked = true := by
  dsimp only
  simp [encodeDictAtFullSource, dictAtPairOutcome, dictAtFallbackOutcome,
    dictAtOutcome, dictAtOptionsCond, dictAtIndentFastCond,
    dictPairSnapshotCollectSource, dictPairSnapshotDeinitSource,
    dictSnapshotEntries, dictSnapshotScan, dictSnapshotFail, witnessPairObs,
    failingPairObs, emptySnapshotState, snapshot_range_2, snapshot_range_0,
    okSlots]

#print axioms DictPairSnapshot_pin_shape
#print axioms encodeDictAt_full_pin_shape
#print axioms dictPairSnapshot_collect_source_denotation
#print axioms dictPairSnapshot_collect_success_invariants
#print axioms dictPairSnapshot_collect_failure_cleanup
#print axioms dictPairSnapshot_deinit_source_denotation
#print axioms encodeDictAtFull_source_denotation
#print axioms encodeDictAtFull_cleanup
#print axioms encodeDictAtFull_copy_failure
#print axioms dictAtFallback_indentFast_route
#print axioms encodeDictAtFull_indentFast_route
#print axioms witness_dictPairSnapshot
#print axioms witness_encodeDictAtFull

end Zjson.Theory.ZigSubset.Encoder
