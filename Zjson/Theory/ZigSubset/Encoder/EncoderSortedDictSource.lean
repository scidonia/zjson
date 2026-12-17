/-
Source-level denotation for `encodeSortedDict` in
`python/src/zigolean_json_ext.zig`.

The slice is pinned by exact text and SHA-256 digest.  The model follows the
source order: `ma_used` clamping and the empty-object `endObjectAt` early
return; the ordered-unicode fast-path gate and its `encodeSortedUnicodeOrdered`
call (proved in `EncoderSortedUnicodeSource`) whose `.ok false` result continues
to the fallback; the stack/heap item-buffer allocation with checked multiplication
and malloc failure; the arena cleanup defer, item-count defer and owned-reference
release defer; the direct unicode collection loop skipping absent values/keys
and failing on a missing span; the `DictWalker` fallback loop over the observed
`next` transcript with lazy key-text arena allocation and `keyBody` capture; and
the final `encodeSortedItems` emission over the collected slice.

The `DictWalker.init` gate uses the pinned `Zjson.CPython.dictWalkerInitSource`
model over the observed dictionary layout/gate, and the step transcript records
the per-call `DictWalker.next` observations.  Raw CPython entry memory,
`unicodeSpan`, `keyBody`, writer outcomes, and heap/arena identities are
explicit call boundaries; `std.mem.sort` is delegated to the proved
`sortItemsSpec` model in `EncoderSortedItemsSource`.  Heap/arena frees and owned-reference
decrements are recorded so cleanup holds on every exit path.
`Encoder.Checks` verifies the pinned source anchor and digest shape.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedItemsSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedUnicodeSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedPairsSource
import Zjson.CPython.DictWalkSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.CPython

/-! ## Pinned source slice -/

/-- Exact text of `encodeSortedDict`
(`python/src/zigolean_json_ext.zig:4087-4181`),
sha256 `2f7bf23357df645dc7520b31ac7f30cbb8b6137ebb39271a3acf545814d93c64`. -/
def encodeSortedDictSourceText : String :=
  "fn encodeSortedDict(ctx: *EncodeCtx, obj: *PyObject, c: *json_encode.Cursor) EncodeFailure!void {\n" ++
  "    const head: *const PyDictPrefix = @ptrCast(obj);\n" ++
  "    const used: usize = if (head.ma_used > 0) @intCast(head.ma_used) else 0;\n" ++
  "    if (used == 0) return ctx.enc.endObjectAt(c, true);\n" ++
  "    if (head.ma_values == null) {\n" ++
  "        if (head.ma_keys) |keys| {\n" ++
  "            if (keys.dk_kind == dict_keys_unicode and keys.dk_log2_index_bytes >= 3 and\n" ++
  "                keys.dk_nentries >= 0)\n" ++
  "            {\n" ++
  "                const indices: [*]u8 = @ptrCast(&keys.dk_indices);\n" ++
  "                const start: [*]u8 = indices +\n" ++
  "                    (@as(usize, 1) << @as(u6, @intCast(keys.dk_log2_index_bytes)));\n" ++
  "                const entries: [*]PyDictUnicodeEntry = @ptrCast(@alignCast(start));\n" ++
  "                const entry_count: usize = @intCast(keys.dk_nentries);\n" ++
  "                if (try encodeSortedUnicodeOrdered(ctx, c, entries, entry_count)) return;\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n" ++
  "    var stack_items: [8]SortItem = undefined;\n" ++
  "    var heap_raw: ?*anyopaque = null;\n" ++
  "    if (used > stack_items.len) {\n" ++
  "        const item_bytes = std.math.mul(usize, used, @sizeOf(SortItem)) catch\n" ++
  "            return error.NoMemory;\n" ++
  "        heap_raw = malloc(item_bytes) orelse return error.NoMemory;\n" ++
  "    }\n" ++
  "    defer if (heap_raw) |raw| free(raw);\n" ++
  "    const items: [*]SortItem = if (heap_raw) |raw|\n" ++
  "        @ptrCast(@alignCast(raw))\n" ++
  "    else\n" ++
  "        &stack_items;\n" ++
  "    var arena_raw: ?*anyopaque = null;\n" ++
  "    defer if (arena_raw) |raw| free(raw);\n" ++
  "\n" ++
  "    var count: usize = 0;\n" ++
  "    defer {\n" ++
  "        for (items[0..count]) |item| {\n" ++
  "            if (item.owned) |o| Py_DecRef(o);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    var direct_unicode = false;\n" ++
  "    if (head.ma_values == null) {\n" ++
  "        if (head.ma_keys) |keys| {\n" ++
  "            if (keys.dk_kind == dict_keys_unicode and keys.dk_log2_index_bytes >= 3 and\n" ++
  "                keys.dk_nentries >= 0)\n" ++
  "            {\n" ++
  "                direct_unicode = true;\n" ++
  "                const indices: [*]u8 = @ptrCast(&keys.dk_indices);\n" ++
  "                const start: [*]u8 = indices +\n" ++
  "                    (@as(usize, 1) << @as(u6, @intCast(keys.dk_log2_index_bytes)));\n" ++
  "                const entries: [*]PyDictUnicodeEntry = @ptrCast(@alignCast(start));\n" ++
  "                const entry_count: usize = @intCast(keys.dk_nentries);\n" ++
  "                var i: usize = 0;\n" ++
  "                while (i < entry_count) : (i += 1) {\n" ++
  "                    const value = entries[i].me_value orelse continue;\n" ++
  "                    const key = entries[i].me_key orelse continue;\n" ++
  "                    const span = unicodeSpan(key) orelse return error.PyFailure;\n" ++
  "                    items[count] = .{\n" ++
  "                        .body = span,\n" ++
  "                        .value = value,\n" ++
  "                        .owned = null,\n" ++
  "                    };\n" ++
  "                    count += 1;\n" ++
  "                }\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n" ++
  "    if (!direct_unicode) {\n" ++
  "        var walker = DictWalker.init(obj);\n" ++
  "        var local_scratch: [json_encode.key_text_cap]u8 = undefined;\n" ++
  "        while (try walker.next()) |pair| {\n" ++
  "            const key_type = pair.key.ob_type;\n" ++
  "            const may_scratch = !(typeIs(key_type, @ptrCast(&PyUnicode_Type)) or\n" ++
  "                typeIs(key_type, @ptrCast(&PyBool_Type)) or\n" ++
  "                pair.key == &_Py_NoneStruct);\n" ++
  "            var scratch: *[json_encode.key_text_cap]u8 = &local_scratch;\n" ++
  "            if (may_scratch) {\n" ++
  "                if (arena_raw == null) {\n" ++
  "                    const arena_bytes = std.math.mul(usize, used, json_encode.key_text_cap) catch\n" ++
  "                        return error.NoMemory;\n" ++
  "                    arena_raw = malloc(arena_bytes) orelse return error.NoMemory;\n" ++
  "                }\n" ++
  "                const arena: [*]u8 = @ptrCast(arena_raw.?);\n" ++
  "                scratch = @ptrCast(arena + count * json_encode.key_text_cap);\n" ++
  "            }\n" ++
  "            const body = try keyBody(ctx, pair.key, scratch);\n" ++
  "            items[count] = .{\n" ++
  "                .body = body.text,\n" ++
  "                .value = pair.value,\n" ++
  "                .owned = body.owned,\n" ++
  "            };\n" ++
  "            count += 1;\n" ++
  "        }\n" ++
  "    }\n" ++
  "    return encodeSortedItems(ctx, c, items[0..count]);\n" ++
  "}\n"

def encodeSortedDictSha256 : String :=
  "2f7bf23357df645dc7520b31ac7f30cbb8b6137ebb39271a3acf545814d93c64"

theorem encodeSortedDict_pin_shape :
    encodeSortedDictSha256.length = 64 := by decide

/-! ## Observations and outcome -/

/-- Abstract observations for `encodeSortedDict`. -/
structure DictSortedObs where
  maUsed : Int
  maValuesNull : Bool
  keysPresent : Bool
  keysKind : Nat
  log2IndexBytes : Nat
  nentries : Int
  indent2 : Bool
  unicodeEntryCount : Nat
  unicodeEntryAt : Nat → SortedUnicodeEntryObs
  writeTextIndented : List UInt8 → Nat → Except SourceError Unit
  writeTextCompact : List UInt8 → Nat → Except SourceError Unit
  heapMulOk : Bool
  heapMallocOk : Bool
  arenaMulOk : Bool
  arenaMallocOk : Bool
  walkerGate : DictGateObs
  walkerLayout : PyDictLayout
  walkerSteps : List (Except SourceError (Option SnapshotPairObs))
  keyBodyAt : Nat → Except SourceError PairKeyBodyObs
  endObject : Except SourceError Unit

/-- Observable result of `encodeSortedDict`, including fast-path outcome,
deferred cleanup, collection, and sorted emission. -/
structure DictSortedOutcome where
  result : Except SourceError Unit
  used : Nat
  fastAttempted : Bool
  fastOutcome : Option SortedUnicodeOutcome
  heapAllocated : Bool
  heapFreed : Bool
  arenaAllocated : Bool
  arenaFreed : Bool
  directUnicode : Bool
  walkerBranch : Bool
  walkerInitKind : Nat
  items : List SortItemObs
  decRefs : List Nat
  sortedOutcome : Option SortedItemsOutcome
  endCalled : Bool
deriving Repr

private def dictSortedUsed (o : DictSortedObs) : Nat :=
  if o.maUsed > 0 then o.maUsed.toNat else 0

/-- The source's unicode fast/direct path gate: no split values, keys present,
combined unicode table, at least 8 index bytes, non-negative entry count. -/
def dictSortedUnicodePath (o : DictSortedObs) : Bool :=
  o.maValuesNull && o.keysPresent && (o.keysKind == dictKeysUnicode) &&
    decide (3 ≤ o.log2IndexBytes) && decide (0 ≤ o.nentries)

/-- The `DictWalker.init` model state from the observed layout and gate. -/
def dictSortedWalkerInit (o : DictSortedObs) : DictWalkerState :=
  dictWalkerInitSource o.walkerLayout o.walkerGate

private def dictSortedUnicodeObs (o : DictSortedObs) : SortedUnicodeObs :=
  { entryCount := o.unicodeEntryCount,
    entryAt := o.unicodeEntryAt,
    indent2 := o.indent2,
    writeIndented := o.writeTextIndented,
    writeCompact := o.writeTextCompact,
    endObject := o.endObject }

private def dictSortedOutcomeBase (o : DictSortedObs) : DictSortedOutcome :=
  { result := .ok (), used := 0, fastAttempted := false,
    fastOutcome := none, heapAllocated := false, heapFreed := false,
    arenaAllocated := false, arenaFreed := false, directUnicode := false,
    walkerBranch := false, walkerInitKind := (dictSortedWalkerInit o).fastKind,
    items := [], decRefs := [], sortedOutcome := none, endCalled := false }

private structure DictCollectResult where
  status : Except SourceError Unit
  items : List SortItemObs
  arenaAllocated : Bool
deriving Repr

private def collectUnicodeEntries (o : DictSortedObs) :
    List Nat → List SortItemObs → DictCollectResult
  | [], items =>
      { status := .ok (), items := items, arenaAllocated := false }
  | i :: rest, items =>
      let e := o.unicodeEntryAt i
      match e.value with
      | none => collectUnicodeEntries o rest items
      | some v =>
          match e.key with
          | none => collectUnicodeEntries o rest items
          | some _ =>
              match e.span with
              | none =>
                  { status := .error .pyFailure, items := items,
                    arenaAllocated := false }
              | some span =>
                  collectUnicodeEntries o rest
                    (items ++ [{ body := span, value := v, owned := none }])

private def processWalkerSteps (o : DictSortedObs) (arenaAllocated : Bool)
    (items : List SortItemObs) :
    List (Except SourceError (Option SnapshotPairObs)) → DictCollectResult
  | [] => { status := .ok (), items := items,
            arenaAllocated := arenaAllocated }
  | step :: rest =>
      match step with
      | .error e =>
          { status := .error e, items := items,
            arenaAllocated := arenaAllocated }
      | .ok none =>
          { status := .ok (), items := items,
            arenaAllocated := arenaAllocated }
      | .ok (some pair) =>
          let mayScratch := !(pair.keyUnicode || pair.keyBool || pair.keyNone)
          let itemOf (body : PairKeyBodyObs) : SortItemObs :=
            { body := body.text, value := pair.value, owned := body.owned }
          if mayScratch && !arenaAllocated then
            if !o.arenaMulOk || !o.arenaMallocOk then
              { status := .error .noMemory, items := items,
                arenaAllocated := arenaAllocated }
            else
              match o.keyBodyAt pair.key with
              | .error e =>
                  { status := .error e, items := items,
                    arenaAllocated := true }
              | .ok body =>
                  processWalkerSteps o true
                    (items ++ [itemOf body]) rest
          else
            match o.keyBodyAt pair.key with
            | .error e =>
                { status := .error e, items := items,
                  arenaAllocated := arenaAllocated }
            | .ok body =>
                processWalkerSteps o arenaAllocated
                  (items ++ [itemOf body]) rest

private def sortedDictFallback (o : DictSortedObs) (used : Nat)
    (fastAttempted : Bool) (fastOutcome : Option SortedUnicodeOutcome)
    (directUnicode walkerBranch : Bool) : DictSortedOutcome :=
  let heapNeeded := used > 8
  let heapOk := !heapNeeded || (o.heapMulOk && o.heapMallocOk)
  if !heapOk then
    { dictSortedOutcomeBase o with result := .error .noMemory, used := used, fastAttempted := fastAttempted, fastOutcome := fastOutcome, directUnicode := directUnicode, walkerBranch := walkerBranch }
  else
    let heapAllocated := heapNeeded
    let cr : DictCollectResult :=
      if directUnicode then
        collectUnicodeEntries o (List.range o.unicodeEntryCount) []
      else
        processWalkerSteps o false [] o.walkerSteps
    let decRefs := cr.items.filterMap (fun item => item.owned)
    match cr.status with
    | .error e =>
        { dictSortedOutcomeBase o with result := .error e, used := used, fastAttempted := fastAttempted, fastOutcome := fastOutcome, heapAllocated := heapAllocated, heapFreed := heapAllocated, arenaAllocated := cr.arenaAllocated, arenaFreed := cr.arenaAllocated, directUnicode := directUnicode, walkerBranch := walkerBranch, items := cr.items, decRefs := decRefs, endCalled := false }
    | .ok () =>
        let sortedObs : SortedItemsObs :=
          { items := cr.items, indent2 := o.indent2,
            writeIndented := o.writeTextIndented,
            writeCompact := o.writeTextCompact,
            endObject := o.endObject }
        let sr := encodeSortedItemsSource sortedObs
        { dictSortedOutcomeBase o with result := sr.result, used := used, fastAttempted := fastAttempted, fastOutcome := fastOutcome, heapAllocated := heapAllocated, heapFreed := heapAllocated, arenaAllocated := cr.arenaAllocated, arenaFreed := cr.arenaAllocated, directUnicode := directUnicode, walkerBranch := walkerBranch, items := cr.items, decRefs := decRefs, sortedOutcome := some sr, endCalled := sr.endCalled }

/-- Exact branch model of `encodeSortedDict`. -/
def encodeSortedDictSource (o : DictSortedObs) : DictSortedOutcome :=
  let used := dictSortedUsed o
  if used = 0 then
    { dictSortedOutcomeBase o with result := o.endObject, used := 0, endCalled := true }
  else if dictSortedUnicodePath o then
    let su := encodeSortedUnicodeOrderedSource (dictSortedUnicodeObs o)
    match su.result with
    | .error e =>
        { dictSortedOutcomeBase o with result := .error e, used := used, fastAttempted := true, fastOutcome := some su, endCalled := su.endCalled }
    | .ok true =>
        { dictSortedOutcomeBase o with result := .ok (), used := used, fastAttempted := true, fastOutcome := some su, endCalled := su.endCalled }
    | .ok false =>
        sortedDictFallback o used true (some su) true false
  else
    sortedDictFallback o used false none false true

theorem encodeSortedDict_source_denotation (o : DictSortedObs) :
    encodeSortedDictSource o =
      (let used := dictSortedUsed o
       if used = 0 then
         { dictSortedOutcomeBase o with result := o.endObject, used := 0, endCalled := true }
       else if dictSortedUnicodePath o then
         let su := encodeSortedUnicodeOrderedSource (dictSortedUnicodeObs o)
         match su.result with
         | .error e =>
             { dictSortedOutcomeBase o with result := .error e, used := used, fastAttempted := true, fastOutcome := some su, endCalled := su.endCalled }
         | .ok true =>
             { dictSortedOutcomeBase o with result := .ok (), used := used, fastAttempted := true, fastOutcome := some su, endCalled := su.endCalled }
         | .ok false =>
             sortedDictFallback o used true (some su) true false
       else
         sortedDictFallback o used false none false true) := by
  rfl

/-! ## Cleanup and branch obligations -/

private theorem sortedDictFallback_cleanup (o : DictSortedObs) (used : Nat)
    (fastAttempted : Bool) (fastOutcome : Option SortedUnicodeOutcome)
    (directUnicode walkerBranch : Bool) :
    let r := sortedDictFallback o used fastAttempted fastOutcome directUnicode walkerBranch
    r.heapFreed = r.heapAllocated ∧
      r.arenaFreed = r.arenaAllocated ∧
      r.decRefs = r.items.filterMap (fun item => item.owned) := by
  unfold sortedDictFallback
  dsimp only
  by_cases hc : used > 8
  · by_cases hmul : o.heapMulOk = true
    · by_cases hmalloc : o.heapMallocOk = true
      · simp [hc, hmul, hmalloc, dictSortedOutcomeBase]
        cases hst : (if directUnicode then
            collectUnicodeEntries o (List.range o.unicodeEntryCount) []
          else processWalkerSteps o false [] o.walkerSteps).status <;>
          simp [hst, dictSortedOutcomeBase]
      · simp [hc, hmul, hmalloc, dictSortedOutcomeBase]
    · simp [hc, hmul, dictSortedOutcomeBase]
  · simp [hc, dictSortedOutcomeBase]
    cases hst : (if directUnicode then
        collectUnicodeEntries o (List.range o.unicodeEntryCount) []
      else processWalkerSteps o false [] o.walkerSteps).status <;>
      simp [hst, dictSortedOutcomeBase]

private theorem sortedDictFallback_branch_fields (o : DictSortedObs) (used : Nat)
    (fastAttempted : Bool) (fastOutcome : Option SortedUnicodeOutcome)
    (directUnicode walkerBranch : Bool) :
    let r := sortedDictFallback o used fastAttempted fastOutcome directUnicode walkerBranch
    r.fastAttempted = fastAttempted ∧
      r.fastOutcome = fastOutcome ∧
      r.directUnicode = directUnicode ∧
      r.walkerBranch = walkerBranch := by
  unfold sortedDictFallback
  dsimp only
  split
  · simp [dictSortedOutcomeBase]
  · cases hst : (if directUnicode then
        collectUnicodeEntries o (List.range o.unicodeEntryCount) []
      else processWalkerSteps o false [] o.walkerSteps).status <;>
      simp [hst, dictSortedOutcomeBase]

/-- Every heap/arena buffer and owned key-body reference is released on every
exit path of `encodeSortedDict` after its allocation/capture. -/
theorem encodeSortedDict_cleanup (o : DictSortedObs) :
    let r := encodeSortedDictSource o
    r.heapFreed = r.heapAllocated ∧
      r.arenaFreed = r.arenaAllocated ∧
      r.decRefs = r.items.filterMap (fun item => item.owned) := by
  unfold encodeSortedDictSource
  dsimp only
  by_cases hused : dictSortedUsed o = 0
  · simp [hused, dictSortedOutcomeBase]
  · simp only [hused, if_false]
    cases hp : dictSortedUnicodePath o with
    | false =>
        simp only [hp, Bool.false_eq_true, if_false]
        exact sortedDictFallback_cleanup o (dictSortedUsed o) false none false true
    | true =>
        simp only [hp, if_true]
        cases hsu : (encodeSortedUnicodeOrderedSource
            (dictSortedUnicodeObs o)).result with
        | error e =>
            simp [hsu, dictSortedOutcomeBase]
        | ok b =>
            cases b with
            | true =>
                simp [hsu, dictSortedOutcomeBase]
            | false =>
                simp [hsu]
                exact sortedDictFallback_cleanup o (dictSortedUsed o) true
                  (some (encodeSortedUnicodeOrderedSource
                    (dictSortedUnicodeObs o))) true false

/-- An empty dictionary returns through `endObjectAt` without the fast path or
any allocation. -/
theorem encodeSortedDict_empty (o : DictSortedObs)
    (h : dictSortedUsed o = 0) :
    (encodeSortedDictSource o).result = o.endObject ∧
      (encodeSortedDictSource o).used = 0 ∧
      (encodeSortedDictSource o).fastAttempted = false ∧
      (encodeSortedDictSource o).fastOutcome = none ∧
      (encodeSortedDictSource o).heapAllocated = false ∧
      (encodeSortedDictSource o).arenaAllocated = false ∧
      (encodeSortedDictSource o).items = [] ∧
      (encodeSortedDictSource o).decRefs = [] ∧
      (encodeSortedDictSource o).endCalled = true := by
  simp [encodeSortedDictSource, h, dictSortedOutcomeBase]

/-- A successful ordered-unicode fast path returns immediately: no fallback
allocation, no walker, and no direct collection. -/
theorem encodeSortedDict_fast_path (o : DictSortedObs)
    (hused : dictSortedUsed o ≠ 0)
    (hpath : dictSortedUnicodePath o = true)
    (hsu : (encodeSortedUnicodeOrderedSource
      (dictSortedUnicodeObs o)).result = .ok true) :
    (encodeSortedDictSource o).result = .ok () ∧
      (encodeSortedDictSource o).used = dictSortedUsed o ∧
      (encodeSortedDictSource o).fastAttempted = true ∧
      (encodeSortedDictSource o).fastOutcome =
        some (encodeSortedUnicodeOrderedSource (dictSortedUnicodeObs o)) ∧
      (encodeSortedDictSource o).heapAllocated = false ∧
      (encodeSortedDictSource o).arenaAllocated = false ∧
      (encodeSortedDictSource o).directUnicode = false ∧
      (encodeSortedDictSource o).walkerBranch = false ∧
      (encodeSortedDictSource o).items = [] ∧
      (encodeSortedDictSource o).decRefs = [] ∧
      (encodeSortedDictSource o).endCalled =
        (encodeSortedUnicodeOrderedSource (dictSortedUnicodeObs o)).endCalled := by
  unfold encodeSortedDictSource
  have h0 : (dictSortedUsed o = 0) = False := by simp [hused]
  simp [h0, hpath, hsu, dictSortedOutcomeBase]

/-- An error from the ordered-unicode fast path propagates without entering the
fallback. -/
theorem encodeSortedDict_fast_path_error (o : DictSortedObs) (e : SourceError)
    (hused : dictSortedUsed o ≠ 0)
    (hpath : dictSortedUnicodePath o = true)
    (hsu : (encodeSortedUnicodeOrderedSource
      (dictSortedUnicodeObs o)).result = .error e) :
    (encodeSortedDictSource o).result = .error e ∧
      (encodeSortedDictSource o).fastAttempted = true ∧
      (encodeSortedDictSource o).fastOutcome =
        some (encodeSortedUnicodeOrderedSource (dictSortedUnicodeObs o)) ∧
      (encodeSortedDictSource o).heapAllocated = false ∧
      (encodeSortedDictSource o).arenaAllocated = false ∧
      (encodeSortedDictSource o).directUnicode = false ∧
      (encodeSortedDictSource o).walkerBranch = false ∧
      (encodeSortedDictSource o).endCalled =
        (encodeSortedUnicodeOrderedSource (dictSortedUnicodeObs o)).endCalled := by
  unfold encodeSortedDictSource
  have h0 : (dictSortedUsed o = 0) = False := by simp [hused]
  simp [h0, hpath, hsu, dictSortedOutcomeBase]

/-- An unsorted unicode fast path falls through to direct unicode collection
and sorted emission, not to the walker. -/
theorem encodeSortedDict_unsorted_fallback (o : DictSortedObs)
    (hused : dictSortedUsed o ≠ 0)
    (hpath : dictSortedUnicodePath o = true)
    (hsu : (encodeSortedUnicodeOrderedSource
      (dictSortedUnicodeObs o)).result = .ok false) :
    (encodeSortedDictSource o).fastAttempted = true ∧
      (encodeSortedDictSource o).fastOutcome =
        some (encodeSortedUnicodeOrderedSource (dictSortedUnicodeObs o)) ∧
      (encodeSortedDictSource o).directUnicode = true ∧
      (encodeSortedDictSource o).walkerBranch = false := by
  have hbf := sortedDictFallback_branch_fields o (dictSortedUsed o) true
    (some (encodeSortedUnicodeOrderedSource (dictSortedUnicodeObs o))) true false
  have h0 : (dictSortedUsed o = 0) = False := by simp [hused]
  simpa [encodeSortedDictSource, h0, hpath, hsu] using hbf

/-- A non-unicode dictionary takes the walker branch with no fast-path call. -/
theorem encodeSortedDict_non_unicode_walker (o : DictSortedObs)
    (hused : dictSortedUsed o ≠ 0)
    (hpath : dictSortedUnicodePath o = false) :
    (encodeSortedDictSource o).fastAttempted = false ∧
      (encodeSortedDictSource o).fastOutcome = none ∧
      (encodeSortedDictSource o).directUnicode = false ∧
      (encodeSortedDictSource o).walkerBranch = true := by
  have hbf := sortedDictFallback_branch_fields o (dictSortedUsed o) false
    none false true
  have h0 : (dictSortedUsed o = 0) = False := by simp [hused]
  simpa [encodeSortedDictSource, h0, hpath] using hbf

/-! ## Non-vacuity witnesses -/

private theorem dict_range_two : List.range 2 = [0, 1] := by decide
private theorem dict_slice_97_98 : sliceLessThanSource [97] [98] = true := by decide
private theorem dict_slice_98_97 : sliceLessThanSource [98] [97] = false := by decide

private def dsWriteOk : List UInt8 → Nat → Except SourceError Unit :=
  fun _ _ => .ok ()

private def dsEntrySorted : Nat → SortedUnicodeEntryObs := fun i =>
  if i = 0 then
    { value := some 10, key := some 1, span := some [97] }
  else
    { value := some 20, key := some 2, span := some [98] }

private def dsEntryDesc : Nat → SortedUnicodeEntryObs := fun i =>
  if i = 0 then
    { value := some 10, key := some 1, span := some [98] }
  else
    { value := some 20, key := some 2, span := some [97] }

private def dsGate : DictGateObs :=
  { valuesPresent := false, keysPresent := true, kind := dictKeysGeneral,
    log2IndexBytes := 3, nentries := 2 }

private def dsWalkerPair0 : SnapshotPairObs :=
  { key := 0, value := 10, keyUnicode := true, keyBool := false, keyNone := false }

private def dsWalkerPair1 : SnapshotPairObs :=
  { key := 1, value := 20, keyUnicode := false, keyBool := false, keyNone := false }

private def dsWalkerSteps : List (Except SourceError (Option SnapshotPairObs)) :=
  [.ok (some dsWalkerPair0), .ok (some dsWalkerPair1), .ok none]

private def dsKeyBodyAt : Nat → Except SourceError PairKeyBodyObs := fun k =>
  if k = 0 then .ok { text := [97], owned := some 42 }
  else if k = 1 then .ok { text := [98], owned := some 43 }
  else .error .pyFailure

private instance decidableEqExceptSourceErrorUnit :
    DecidableEq (Except SourceError Unit) := by
  intro a b
  cases a with
  | ok ua =>
      cases ua
      cases b with
      | ok ub =>
          cases ub
          exact isTrue rfl
      | error eb => exact isFalse (by intro h; cases h)
  | error ea =>
      cases b with
      | ok ub =>
          cases ub
          exact isFalse (by intro h; cases h)
      | error eb =>
          exact if h : ea = eb then
            isTrue (by simp [h])
          else
            isFalse (by intro h'; injection h' with h''; exact h h'')

private def dsBase : DictSortedObs :=
  { maUsed := 2, maValuesNull := true, keysPresent := true,
    keysKind := dictKeysUnicode, log2IndexBytes := 3, nentries := 2,
    indent2 := false, unicodeEntryCount := 2, unicodeEntryAt := dsEntrySorted,
    writeTextIndented := dsWriteOk, writeTextCompact := dsWriteOk,
    heapMulOk := true, heapMallocOk := true,
    arenaMulOk := true, arenaMallocOk := true,
    walkerGate := dsGate, walkerLayout := {},
    walkerSteps := dsWalkerSteps, keyBodyAt := dsKeyBodyAt,
    endObject := .ok () }

private theorem ds_dict_fast_sorted_result :
    (encodeSortedUnicodeOrderedSource
      (dictSortedUnicodeObs dsBase)).result = .ok true := by
  rfl

private theorem ds_dict_fast_desc_result :
    (encodeSortedUnicodeOrderedSource
      (dictSortedUnicodeObs
        { dsBase with unicodeEntryAt := dsEntryDesc })).result =
        .ok false := by
  rfl

theorem witness_encodeSortedDict :
    let ordered := dsBase
    let desc := { dsBase with unicodeEntryAt := dsEntryDesc }
    let walker := { dsBase with maValuesNull := false }
    let walkerErr : DictSortedObs :=
      { dsBase with maValuesNull := false, walkerSteps := [.ok (some dsWalkerPair0), .error .pyFailure] }
    let heapFails : DictSortedObs :=
      { dsBase with maUsed := 9, maValuesNull := false, heapMallocOk := false }
    let empty : DictSortedObs :=
      { dsBase with maUsed := 0 }
    let rOrd := encodeSortedDictSource ordered
    let rDesc := encodeSortedDictSource desc
    let rWalk := encodeSortedDictSource walker
    let rErr := encodeSortedDictSource walkerErr
    let rHeap := encodeSortedDictSource heapFails
    let rEmpty := encodeSortedDictSource empty
    rOrd.result = .ok () ∧ rOrd.fastAttempted = true ∧
      rOrd.fastOutcome.isSome = true ∧
      rOrd.heapAllocated = false ∧ rOrd.arenaAllocated = false ∧
      rOrd.directUnicode = false ∧ rOrd.walkerBranch = false ∧
      rOrd.endCalled = true ∧ rOrd.walkerInitKind = dictKeysGeneral ∧
      rDesc.result = .ok () ∧ rDesc.fastAttempted = true ∧
      rDesc.fastOutcome.isSome = true ∧
      rDesc.directUnicode = true ∧ rDesc.walkerBranch = false ∧
      rDesc.heapAllocated = false ∧ rDesc.arenaAllocated = false ∧
      rDesc.decRefs = [] ∧ rDesc.items.length = 2 ∧
      rDesc.endCalled = true ∧
      rDesc.sortedOutcome.map
        (fun sr => (sr.sortCalled, sr.emitted, sr.endCalled)) =
          some (true, 2, true) ∧
      rWalk.result = .ok () ∧ rWalk.fastAttempted = false ∧
      rWalk.fastOutcome.isNone = true ∧ rWalk.directUnicode = false ∧
      rWalk.walkerBranch = true ∧ rWalk.heapAllocated = false ∧
      rWalk.arenaAllocated = true ∧ rWalk.arenaFreed = true ∧
      rWalk.decRefs = [42, 43] ∧ rWalk.items.length = 2 ∧
      rWalk.endCalled = true ∧
      rWalk.sortedOutcome.map
        (fun sr => (sr.sortCalled, sr.emitted, sr.endCalled)) =
          some (false, 2, true) ∧
      rErr.result = .error .pyFailure ∧ rErr.items.length = 1 ∧
      rErr.decRefs = [42] ∧ rErr.arenaAllocated = false ∧
      rErr.endCalled = false ∧ rErr.sortedOutcome.isNone = true ∧
      rHeap.result = .error .noMemory ∧ rHeap.heapAllocated = false ∧
      rHeap.heapFreed = false ∧ rHeap.items = [] ∧ rHeap.decRefs = [] ∧
      rHeap.endCalled = false ∧
      rEmpty.result = .ok () ∧ rEmpty.used = 0 ∧
      rEmpty.fastAttempted = false ∧ rEmpty.endCalled = true ∧
      rEmpty.items = [] := by
  dsimp only
  decide

#print axioms encodeSortedDict_pin_shape
#print axioms encodeSortedDict_source_denotation
#print axioms encodeSortedDict_cleanup
#print axioms encodeSortedDict_empty
#print axioms encodeSortedDict_fast_path
#print axioms encodeSortedDict_fast_path_error
#print axioms encodeSortedDict_unsorted_fallback
#print axioms encodeSortedDict_non_unicode_walker
#print axioms witness_encodeSortedDict

end Zjson.Theory.ZigSubset.Encoder
