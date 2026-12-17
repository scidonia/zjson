/-
Source-level denotation for `encodeDictPairsWithOptions` in
`python/src/zigolean_json_ext.zig`.

The slice is pinned by exact text and SHA-256 digest.  The model follows the
source order: the unconditional `beginObjectAt` with its error return; the
`sort_keys` branch with the 8-item stack buffer, checked heap allocation and
cleanup defer, lazy key-text arena allocation and cleanup defer, per-pair
`unicodeSpan` or `keyBody` capture, owned-reference release defer in built
order, and delegation to `encodeSortedItems`; then the non-`non_str_keys`
indented entry loop; then the `non_str_keys` special-entry loop selected by
`indent_2`; both entry loops stop at the first writer error and call
`endObjectAt` only after every pair is written.

Raw CPython object/type observations, `unicodeSpan`, `keyBody`, and
entry-writer outcomes are explicit call boundaries; `std.mem.sort` is
delegated to the proved `sortItemsSpec` model in `EncoderSortedItemsSource`.
Heap/arena
allocations and every deferred free and owned-reference decrement are recorded
so the cleanup obligation is checkable on every exit path.
`Encoder.Checks` verifies the pinned source anchor and digest shape.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderSortedItemsSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

/-! ## Pinned source slice -/

/-- Exact text of `encodeDictPairsWithOptions`
(`python/src/zigolean_json_ext.zig:3414-3493`),
sha256 `9109e5c926c5c48f988094b5d2dab06146d4805a410528df48f0cfe16efcc801`. -/
def encodeDictPairsWithOptionsSourceText : String :=
  "fn encodeDictPairsWithOptions(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    guard: *PyObject,\n" ++
  "    pairs: [*]const SnapshotPair,\n" ++
  "    count: usize,\n" ++
  "    unicode_keys: bool,\n" ++
  ") EncodeFailure!void {\n" ++
  "    try ctx.enc.beginObjectAt(c, guard, true);\n" ++
  "    if (ctx.enc.opts.sort_keys) {\n" ++
  "        var stack_items: [8]SortItem = undefined;\n" ++
  "        var heap_raw: ?*anyopaque = null;\n" ++
  "        defer if (heap_raw) |raw| free(raw);\n" ++
  "        if (count > stack_items.len) {\n" ++
  "            const bytes = std.math.mul(usize, count, @sizeOf(SortItem)) catch\n" ++
  "                return error.NoMemory;\n" ++
  "            heap_raw = malloc(bytes) orelse return error.NoMemory;\n" ++
  "        }\n" ++
  "        const items: [*]SortItem = if (heap_raw) |raw|\n" ++
  "            @ptrCast(@alignCast(raw))\n" ++
  "        else\n" ++
  "            &stack_items;\n" ++
  "        var arena_raw: ?*anyopaque = null;\n" ++
  "        defer if (arena_raw) |raw| free(raw);\n" ++
  "        var built: usize = 0;\n" ++
  "        defer {\n" ++
  "            for (items[0..built]) |item| {\n" ++
  "                if (item.owned) |o| Py_DecRef(o);\n" ++
  "            }\n" ++
  "        }\n" ++
  "        var local_scratch: [json_encode.key_text_cap]u8 = undefined;\n" ++
  "        var i: usize = 0;\n" ++
  "        while (i < count) : (i += 1) {\n" ++
  "            const pair = pairs[i];\n" ++
  "            if (unicode_keys) {\n" ++
  "                const span = unicodeSpan(pair.key) orelse return error.PyFailure;\n" ++
  "                items[built] = .{ .body = span, .value = pair.value, .owned = null };\n" ++
  "            } else {\n" ++
  "                const key_type = pair.key.ob_type;\n" ++
  "                const may_scratch = !(typeIs(key_type, @ptrCast(&PyUnicode_Type)) or\n" ++
  "                    typeIs(key_type, @ptrCast(&PyBool_Type)) or\n" ++
  "                    pair.key == &_Py_NoneStruct);\n" ++
  "                var scratch: *[json_encode.key_text_cap]u8 = &local_scratch;\n" ++
  "                if (may_scratch) {\n" ++
  "                    if (arena_raw == null) {\n" ++
  "                        const arena_bytes = std.math.mul(usize, count, json_encode.key_text_cap) catch\n" ++
  "                            return error.NoMemory;\n" ++
  "                        arena_raw = malloc(arena_bytes) orelse return error.NoMemory;\n" ++
  "                    }\n" ++
  "                    const arena: [*]u8 = @ptrCast(arena_raw.?);\n" ++
  "                    scratch = @ptrCast(arena + built * json_encode.key_text_cap);\n" ++
  "                }\n" ++
  "                const body = try keyBody(ctx, pair.key, scratch);\n" ++
  "                items[built] = .{ .body = body.text, .value = pair.value, .owned = body.owned };\n" ++
  "            }\n" ++
  "            built += 1;\n" ++
  "        }\n" ++
  "        return encodeSortedItems(ctx, c, items[0..count]);\n" ++
  "    }\n" ++
  "    if (!ctx.enc.opts.non_str_keys) {\n" ++
  "        var first = true;\n" ++
  "        var i: usize = 0;\n" ++
  "        while (i < count) : (i += 1) {\n" ++
  "            try encodeEntryIndented(ctx, c, &first, pairs[i].key, pairs[i].value);\n" ++
  "        }\n" ++
  "        return ctx.enc.endObjectAt(c, true);\n" ++
  "    }\n" ++
  "    var first = true;\n" ++
  "    var i: usize = 0;\n" ++
  "    if (ctx.enc.opts.indent_2) {\n" ++
  "        while (i < count) : (i += 1) {\n" ++
  "            try encodeEntrySpecial(ctx, c, &first, pairs[i].key, pairs[i].value, true);\n" ++
  "        }\n" ++
  "    } else {\n" ++
  "        while (i < count) : (i += 1) {\n" ++
  "            try encodeEntrySpecial(ctx, c, &first, pairs[i].key, pairs[i].value, false);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    return ctx.enc.endObjectAt(c, true);\n" ++
  "}\n"

def encodeDictPairsWithOptionsSha256 : String :=
  "9109e5c926c5c48f988094b5d2dab06146d4805a410528df48f0cfe16efcc801"

theorem encodeDictPairsWithOptions_pin_shape :
    encodeDictPairsWithOptionsSha256.length = 64 := by decide

/-! ## Pair and key-body observations -/

/-- One `SnapshotPair`: key/value observations and the key's exact type flags
used by the `may_scratch` test. -/
structure SnapshotPairObs where
  key : Nat
  value : Nat
  keyUnicode : Bool
  keyBool : Bool
  keyNone : Bool
deriving Repr, DecidableEq

/-- Observed `keyBody` result: key text bytes and the optional owned reference
released by the caller's defer. -/
structure PairKeyBodyObs where
  text : List UInt8
  owned : Option Nat
deriving Repr, DecidableEq

/-- Abstract observations for `encodeDictPairsWithOptions`. -/
structure DictPairsOptionsObs where
  beginObject : Except SourceError Unit
  sortKeys : Bool
  nonStrKeys : Bool
  indent2 : Bool
  count : Nat
  unicodeKeys : Bool
  pairAt : Nat → SnapshotPairObs
  unicodeSpanAt : Nat → Option (List UInt8)
  keyBodyAt : Nat → Except SourceError PairKeyBodyObs
  heapMulOk : Bool
  heapMallocOk : Bool
  arenaMulOk : Bool
  arenaMallocOk : Bool
  writeIndented : List UInt8 → Nat → Except SourceError Unit
  writeCompact : List UInt8 → Nat → Except SourceError Unit
  writeEntryIndented : Nat → Except SourceError Unit
  writeEntrySpecial : Bool → Nat → Except SourceError Unit
  endObject : Except SourceError Unit

/-- The source route taken by `encodeDictPairsWithOptions`. -/
inductive PairOptionsRoute
  | sortKeys
  | indented
  | special
deriving Repr, DecidableEq

/-- Observable result of `encodeDictPairsWithOptions`, including deferred
cleanup and entry-emission side effects. -/
structure DictPairsOptionsOutcome where
  result : Except SourceError Unit
  route : Option PairOptionsRoute
  beginCalled : Bool
  beginOk : Bool
  heapAllocated : Bool
  heapFreed : Bool
  arenaAllocated : Bool
  arenaFreed : Bool
  built : Nat
  items : List SortItemObs
  decRefs : List Nat
  sortCalled : Bool
  sortedOutcome : Option SortedItemsOutcome
  entryWrites : Nat
  endCalled : Bool
deriving Repr

/-! ## Sort-key branch model -/

private structure PairBuildState where
  items : List SortItemObs
  arenaAllocated : Bool
deriving Repr, DecidableEq

private structure PairBuildResult where
  state : PairBuildState
  status : Except SourceError Unit
deriving Repr

private def pairBuildAdd (st : PairBuildState) (item : SortItemObs)
    (arenaAllocated : Bool) : PairBuildState :=
  { items := st.items ++ [item], arenaAllocated := arenaAllocated }

private def pairOptionsBuildItem (o : DictPairsOptionsObs) (i : Nat)
    (st : PairBuildState) : PairBuildResult :=
  let pair := o.pairAt i
  if o.unicodeKeys then
    match o.unicodeSpanAt pair.key with
    | none => { state := st, status := .error .pyFailure }
    | some span =>
        { state := pairBuildAdd st
            { body := span, value := pair.value, owned := none }
            st.arenaAllocated,
          status := .ok () }
  else
    let mayScratch := !(pair.keyUnicode || pair.keyBool || pair.keyNone)
    let itemOf (body : PairKeyBodyObs) : SortItemObs :=
      { body := body.text, value := pair.value, owned := body.owned }
    if mayScratch && !st.arenaAllocated then
      if !o.arenaMulOk || !o.arenaMallocOk then
        { state := st, status := .error .noMemory }
      else
        match o.keyBodyAt pair.key with
        | .error e =>
            { state := { st with arenaAllocated := true }, status := .error e }
        | .ok body =>
            { state := pairBuildAdd st (itemOf body) true, status := .ok () }
    else
      match o.keyBodyAt pair.key with
      | .error e => { state := st, status := .error e }
      | .ok body =>
          { state := pairBuildAdd st (itemOf body) st.arenaAllocated,
            status := .ok () }

private def pairOptionsBuild (o : DictPairsOptionsObs) :
    List Nat → PairBuildState → PairBuildResult
  | [], st => { state := st, status := .ok () }
  | i :: rest, st =>
      let r := pairOptionsBuildItem o i st
      match r.status with
      | .error e => { state := r.state, status := .error e }
      | .ok () => pairOptionsBuild o rest r.state

private def pairOptionsSortOutcome (o : DictPairsOptionsObs) :
    DictPairsOptionsOutcome :=
  let heapNeeded := o.count > 8
  let heapOk := !heapNeeded || (o.heapMulOk && o.heapMallocOk)
  if !heapOk then
    { result := .error .noMemory, route := some .sortKeys,
      beginCalled := true, beginOk := true, heapAllocated := false,
      heapFreed := false, arenaAllocated := false, arenaFreed := false,
      built := 0, items := [], decRefs := [], sortCalled := false,
      sortedOutcome := none, entryWrites := 0, endCalled := false }
  else
    let heapAllocated := heapNeeded
    let br := pairOptionsBuild o (List.range o.count)
      { items := [], arenaAllocated := false }
    let decRefs := br.state.items.filterMap (fun item => item.owned)
    let arenaAlloc := br.state.arenaAllocated
    match br.status with
    | .error e =>
        { result := .error e, route := some .sortKeys,
          beginCalled := true, beginOk := true,
          heapAllocated := heapAllocated, heapFreed := heapAllocated,
          arenaAllocated := arenaAlloc, arenaFreed := arenaAlloc,
          built := br.state.items.length, items := br.state.items,
          decRefs := decRefs, sortCalled := false, sortedOutcome := none,
          entryWrites := 0, endCalled := false }
    | .ok () =>
        let sortedObs : SortedItemsObs :=
          { items := br.state.items, indent2 := o.indent2,
            writeIndented := o.writeIndented, writeCompact := o.writeCompact,
            endObject := o.endObject }
        let sr := encodeSortedItemsSource sortedObs
        { result := sr.result, route := some .sortKeys,
          beginCalled := true, beginOk := true,
          heapAllocated := heapAllocated, heapFreed := heapAllocated,
          arenaAllocated := arenaAlloc, arenaFreed := arenaAlloc,
          built := br.state.items.length, items := br.state.items,
          decRefs := decRefs, sortCalled := sr.sortCalled,
          sortedOutcome := some sr, entryWrites := sr.emitted,
          endCalled := sr.endCalled }

/-! ## Non-sort entry loops -/

private structure EntryWriteResult where
  result : Except SourceError Unit
  writes : Nat
  endCalled : Bool
deriving Repr

private def pairOptionsIndentedLoop (o : DictPairsOptionsObs) (writes : Nat) :
    List Nat → EntryWriteResult
  | [] => { result := o.endObject, writes := writes, endCalled := true }
  | i :: rest =>
      match o.writeEntryIndented i with
      | .error e => { result := .error e, writes := writes, endCalled := false }
      | .ok () => pairOptionsIndentedLoop o (writes + 1) rest

private def pairOptionsSpecialLoop (o : DictPairsOptionsObs) (indent : Bool)
    (writes : Nat) : List Nat → EntryWriteResult
  | [] => { result := o.endObject, writes := writes, endCalled := true }
  | i :: rest =>
      match o.writeEntrySpecial indent i with
      | .error e => { result := .error e, writes := writes, endCalled := false }
      | .ok () => pairOptionsSpecialLoop o indent (writes + 1) rest

/-- Exact branch model of `encodeDictPairsWithOptions`. -/
def encodeDictPairsWithOptionsSource (o : DictPairsOptionsObs) :
    DictPairsOptionsOutcome :=
  match o.beginObject with
  | .error e =>
      { result := .error e, route := none, beginCalled := true, beginOk := false,
        heapAllocated := false, heapFreed := false, arenaAllocated := false,
        arenaFreed := false, built := 0, items := [], decRefs := [],
        sortCalled := false, sortedOutcome := none, entryWrites := 0,
        endCalled := false }
  | .ok () =>
      if o.sortKeys then pairOptionsSortOutcome o
      else if !o.nonStrKeys then
        let er := pairOptionsIndentedLoop o 0 (List.range o.count)
        { result := er.result, route := some .indented,
          beginCalled := true, beginOk := true, heapAllocated := false,
          heapFreed := false, arenaAllocated := false, arenaFreed := false,
          built := 0, items := [], decRefs := [], sortCalled := false,
          sortedOutcome := none, entryWrites := er.writes,
          endCalled := er.endCalled }
      else
        let er := pairOptionsSpecialLoop o o.indent2 0 (List.range o.count)
        { result := er.result, route := some .special,
          beginCalled := true, beginOk := true, heapAllocated := false,
          heapFreed := false, arenaAllocated := false, arenaFreed := false,
          built := 0, items := [], decRefs := [], sortCalled := false,
          sortedOutcome := none, entryWrites := er.writes,
          endCalled := er.endCalled }

theorem encodeDictPairsWithOptions_source_denotation
    (o : DictPairsOptionsObs) :
    encodeDictPairsWithOptionsSource o =
      (match o.beginObject with
       | .error e =>
           { result := .error e, route := none, beginCalled := true,
             beginOk := false, heapAllocated := false, heapFreed := false,
             arenaAllocated := false, arenaFreed := false, built := 0,
             items := [], decRefs := [], sortCalled := false,
             sortedOutcome := none, entryWrites := 0, endCalled := false }
       | .ok () =>
           if o.sortKeys then pairOptionsSortOutcome o
           else if !o.nonStrKeys then
             let er := pairOptionsIndentedLoop o 0 (List.range o.count)
             { result := er.result, route := some .indented,
               beginCalled := true, beginOk := true, heapAllocated := false,
               heapFreed := false, arenaAllocated := false, arenaFreed := false,
               built := 0, items := [], decRefs := [], sortCalled := false,
               sortedOutcome := none, entryWrites := er.writes,
               endCalled := er.endCalled }
           else
             let er := pairOptionsSpecialLoop o o.indent2 0 (List.range o.count)
             { result := er.result, route := some .special,
               beginCalled := true, beginOk := true, heapAllocated := false,
               heapFreed := false, arenaAllocated := false, arenaFreed := false,
               built := 0, items := [], decRefs := [], sortCalled := false,
               sortedOutcome := none, entryWrites := er.writes,
               endCalled := er.endCalled }) := by
  rfl

/-! ## Branch and cleanup obligations -/

/-- A failing `beginObjectAt` returns before any allocation or entry write. -/
theorem encodeDictPairsWithOptions_begin_failure (o : DictPairsOptionsObs)
    (e : SourceError) (h : o.beginObject = .error e) :
    (encodeDictPairsWithOptionsSource o).result = .error e ∧
      (encodeDictPairsWithOptionsSource o).beginCalled = true ∧
      (encodeDictPairsWithOptionsSource o).beginOk = false ∧
      (encodeDictPairsWithOptionsSource o).route = none ∧
      (encodeDictPairsWithOptionsSource o).heapAllocated = false ∧
      (encodeDictPairsWithOptionsSource o).arenaAllocated = false ∧
      (encodeDictPairsWithOptionsSource o).items = [] ∧
      (encodeDictPairsWithOptionsSource o).decRefs = [] ∧
      (encodeDictPairsWithOptionsSource o).endCalled = false := by
  simp [encodeDictPairsWithOptionsSource, h]

/-- The sort-key branch releases every allocated heap/arena buffer and every
owned key-body reference, on success and on every failure path after `begin`. -/
theorem encodeDictPairsWithOptions_sort_cleanup (o : DictPairsOptionsObs)
    (hbegin : o.beginObject = .ok ()) (hsort : o.sortKeys = true) :
    let r := encodeDictPairsWithOptionsSource o
    r.route = some .sortKeys ∧
      r.heapFreed = r.heapAllocated ∧
      r.arenaFreed = r.arenaAllocated ∧
      r.decRefs = r.items.filterMap (fun item => item.owned) := by
  simp only [encodeDictPairsWithOptionsSource, hbegin, hsort]
  unfold pairOptionsSortOutcome
  dsimp only
  by_cases hc : 8 < o.count
  · by_cases hmul : o.heapMulOk = true
    · by_cases hmalloc : o.heapMallocOk = true
      · simp [hc, hmul, hmalloc]
        cases hst : (pairOptionsBuild o (List.range o.count)
            { items := [], arenaAllocated := false }).status <;>
          simp [hst]
      · simp [hc, hmul, hmalloc]
    · simp [hc, hmul]
  · simp [hc]
    cases hst : (pairOptionsBuild o (List.range o.count)
        { items := [], arenaAllocated := false }).status <;>
      simp [hst]

/-- A non-sort branch allocates neither the heap item buffer nor the key-text
arena and performs no owned-reference decrements. -/
theorem encodeDictPairsWithOptions_non_sort_no_allocs (o : DictPairsOptionsObs)
    (hbegin : o.beginObject = .ok ()) (hsort : o.sortKeys = false) :
    (encodeDictPairsWithOptionsSource o).heapAllocated = false ∧
      (encodeDictPairsWithOptionsSource o).heapFreed = false ∧
      (encodeDictPairsWithOptionsSource o).arenaAllocated = false ∧
      (encodeDictPairsWithOptionsSource o).arenaFreed = false ∧
      (encodeDictPairsWithOptionsSource o).decRefs = [] ∧
      (encodeDictPairsWithOptionsSource o).built = 0 := by
  unfold encodeDictPairsWithOptionsSource
  cases o.nonStrKeys with
  | false => simp [hbegin, hsort]
  | true => simp [hbegin, hsort]

private theorem pairOptionsIndentedLoop_no_end_on_error
    (o : DictPairsOptionsObs) (writes : Nat) (e : SourceError) :
    ∀ l : List Nat,
      o.endObject = .ok () →
      (pairOptionsIndentedLoop o writes l).result = .error e →
      (pairOptionsIndentedLoop o writes l).endCalled = false := by
  intro l
  induction l generalizing writes with
  | nil =>
      intro hend hem
      simp [pairOptionsIndentedLoop, hend] at hem
  | cons i rest ih =>
      intro hend hem
      cases hw : o.writeEntryIndented i with
      | error err => simp [pairOptionsIndentedLoop, hw]
      | ok unit =>
          simp [pairOptionsIndentedLoop, hw] at hem ⊢
          exact ih (writes + 1) hend hem

private theorem pairOptionsSpecialLoop_no_end_on_error
    (o : DictPairsOptionsObs) (indent : Bool) (writes : Nat)
    (e : SourceError) :
    ∀ l : List Nat,
      o.endObject = .ok () →
      (pairOptionsSpecialLoop o indent writes l).result = .error e →
      (pairOptionsSpecialLoop o indent writes l).endCalled = false := by
  intro l
  induction l generalizing writes with
  | nil =>
      intro hend hem
      simp [pairOptionsSpecialLoop, hend] at hem
  | cons i rest ih =>
      intro hend hem
      cases hw : o.writeEntrySpecial indent i with
      | error err => simp [pairOptionsSpecialLoop, hw]
      | ok unit =>
          simp [pairOptionsSpecialLoop, hw] at hem ⊢
          exact ih (writes + 1) hend hem

/-- In the indented non-str-keys branch, a writer error never calls
`endObjectAt` when `endObject` would succeed. -/
theorem encodeDictPairsWithOptions_indented_no_end_on_error
    (o : DictPairsOptionsObs) (e : SourceError)
    (hbegin : o.beginObject = .ok ()) (hsort : o.sortKeys = false)
    (hnon : o.nonStrKeys = false) (hend : o.endObject = .ok ())
    (herr : (encodeDictPairsWithOptionsSource o).result = .error e) :
    (encodeDictPairsWithOptionsSource o).endCalled = false := by
  unfold encodeDictPairsWithOptionsSource at herr ⊢
  simp only [hbegin, hsort, hnon, Bool.not_false, if_true, if_false] at herr ⊢
  exact pairOptionsIndentedLoop_no_end_on_error o 0 e (List.range o.count) hend herr

/-- In the special non-str-keys branch, a writer error never calls
`endObjectAt` when `endObject` would succeed. -/
theorem encodeDictPairsWithOptions_special_no_end_on_error
    (o : DictPairsOptionsObs) (e : SourceError)
    (hbegin : o.beginObject = .ok ()) (hsort : o.sortKeys = false)
    (hnon : o.nonStrKeys = true) (hend : o.endObject = .ok ())
    (herr : (encodeDictPairsWithOptionsSource o).result = .error e) :
    (encodeDictPairsWithOptionsSource o).endCalled = false := by
  unfold encodeDictPairsWithOptionsSource at herr ⊢
  simp only [hbegin, hsort, hnon, Bool.not_true, if_false, if_true] at herr ⊢
  exact pairOptionsSpecialLoop_no_end_on_error o o.indent2 0 e
    (List.range o.count) hend herr

/-! ## Non-vacuity witnesses -/

private theorem pairs_range_two : List.range 2 = [0, 1] := by decide
private theorem pairs_slice_97_98 : sliceLessThanSource [97] [98] = true := by decide
private theorem pairs_slice_98_97 : sliceLessThanSource [98] [97] = false := by decide

private def okPairWrite : List UInt8 → Nat → Except SourceError Unit :=
  fun _ _ => .ok ()

private def okIndentedEntry : Nat → Except SourceError Unit :=
  fun _ => .ok ()

private def okSpecialEntry : Bool → Nat → Except SourceError Unit :=
  fun _ _ => .ok ()

private def pairObsZero : SnapshotPairObs :=
  { key := 0, value := 10, keyUnicode := true, keyBool := false, keyNone := false }

private def pairObsOne : SnapshotPairObs :=
  { key := 1, value := 20, keyUnicode := true, keyBool := false, keyNone := false }

theorem witness_encodeDictPairsWithOptions :
    let base : DictPairsOptionsObs :=
      { beginObject := .ok (), sortKeys := true, nonStrKeys := false,
        indent2 := false, count := 2, unicodeKeys := true,
        pairAt := fun i => if i = 0 then pairObsZero else pairObsOne,
        unicodeSpanAt := fun k => if k = 0 then some [98] else some [97],
        keyBodyAt := fun _ => .ok { text := [97], owned := none },
        heapMulOk := true, heapMallocOk := true,
        arenaMulOk := true, arenaMallocOk := true,
        writeIndented := okPairWrite, writeCompact := okPairWrite,
        writeEntryIndented := okIndentedEntry,
        writeEntrySpecial := okSpecialEntry, endObject := .ok () }
    let heapFails : DictPairsOptionsObs :=
      { base with count := 9, heapMallocOk := false }
    let bodyPairAt : Nat → SnapshotPairObs := fun i =>
      if i = 0 then pairObsZero else { pairObsOne with keyUnicode := false }
    let bodyKeyAt : Nat → Except SourceError PairKeyBodyObs := fun k =>
      if k = 0 then .ok { text := [97], owned := some 42 }
      else .error .pyFailure
    let bodyFails : DictPairsOptionsObs :=
      { base with unicodeKeys := false, pairAt := bodyPairAt, keyBodyAt := bodyKeyAt }
    let arenaFails : DictPairsOptionsObs :=
      { bodyFails with
        keyBodyAt := (fun _ => .ok { text := [97], owned := some 42 }),
        arenaMallocOk := false }
    let indented : DictPairsOptionsObs :=
      { base with sortKeys := false, nonStrKeys := false, count := 2 }
    let indentedFails : DictPairsOptionsObs :=
      { indented with writeEntryIndented := fun i =>
          if i = 1 then .error .depthExceeded else .ok () }
    let special : DictPairsOptionsObs :=
      { base with sortKeys := false, nonStrKeys := true, indent2 := true, writeEntrySpecial := okSpecialEntry }
    let beginFails : DictPairsOptionsObs :=
      { base with beginObject := .error .nonStringKeyType }
    let r := encodeDictPairsWithOptionsSource base
    r.result = .ok () ∧ r.route = some .sortKeys ∧ r.beginCalled = true ∧
      r.beginOk = true ∧ r.heapAllocated = false ∧ r.heapFreed = false ∧
      r.arenaAllocated = false ∧ r.arenaFreed = false ∧ r.built = 2 ∧
      r.items.length = 2 ∧ r.decRefs = [] ∧ r.sortCalled = true ∧
      r.entryWrites = 2 ∧ r.endCalled = true ∧
      (match r.sortedOutcome with
       | some sr => sr.emittedItems.length = 2 ∧ sr.sortCalled = true ∧
           sr.endCalled = true
       | none => False) ∧
      (encodeDictPairsWithOptionsSource heapFails).result = .error .noMemory ∧
      (encodeDictPairsWithOptionsSource heapFails).heapAllocated = false ∧
      (encodeDictPairsWithOptionsSource heapFails).heapFreed = false ∧
      (encodeDictPairsWithOptionsSource heapFails).built = 0 ∧
      (encodeDictPairsWithOptionsSource bodyFails).result = .error .pyFailure ∧
      (encodeDictPairsWithOptionsSource bodyFails).built = 1 ∧
      (encodeDictPairsWithOptionsSource bodyFails).arenaAllocated = true ∧
      (encodeDictPairsWithOptionsSource bodyFails).arenaFreed = true ∧
      (encodeDictPairsWithOptionsSource bodyFails).decRefs = [42] ∧
      (encodeDictPairsWithOptionsSource bodyFails).endCalled = false ∧
      (encodeDictPairsWithOptionsSource arenaFails).result = .error .noMemory ∧
      (encodeDictPairsWithOptionsSource arenaFails).arenaAllocated = false ∧
      (encodeDictPairsWithOptionsSource arenaFails).arenaFreed = false ∧
      (encodeDictPairsWithOptionsSource indented).result = .ok () ∧
      (encodeDictPairsWithOptionsSource indented).route = some .indented ∧
      (encodeDictPairsWithOptionsSource indented).entryWrites = 2 ∧
      (encodeDictPairsWithOptionsSource indented).endCalled = true ∧
      (encodeDictPairsWithOptionsSource indentedFails).result =
        .error .depthExceeded ∧
      (encodeDictPairsWithOptionsSource indentedFails).entryWrites = 1 ∧
      (encodeDictPairsWithOptionsSource indentedFails).endCalled = false ∧
      (encodeDictPairsWithOptionsSource special).result = .ok () ∧
      (encodeDictPairsWithOptionsSource special).route = some .special ∧
      (encodeDictPairsWithOptionsSource special).entryWrites = 2 ∧
      (encodeDictPairsWithOptionsSource special).endCalled = true ∧
      (encodeDictPairsWithOptionsSource beginFails).result =
        .error .nonStringKeyType ∧
      (encodeDictPairsWithOptionsSource beginFails).beginCalled = true ∧
      (encodeDictPairsWithOptionsSource beginFails).beginOk = false ∧
      (encodeDictPairsWithOptionsSource beginFails).route = none := by
  dsimp only
  simp [encodeDictPairsWithOptionsSource, pairOptionsSortOutcome,
    pairOptionsBuild, pairOptionsBuildItem, pairBuildAdd,
    pairOptionsIndentedLoop,     pairOptionsSpecialLoop, encodeSortedItemsSource, sortedItemsPreScan,
    sortedItemsEmit, sortItemsSpec, sortItemInsert, sortItemsLessThanSource,
    pairObsZero, pairObsOne,
    okPairWrite, okIndentedEntry, okSpecialEntry,
    pairs_range_two, pairs_slice_97_98, pairs_slice_98_97]

#print axioms encodeDictPairsWithOptions_pin_shape
#print axioms encodeDictPairsWithOptions_source_denotation
#print axioms encodeDictPairsWithOptions_begin_failure
#print axioms encodeDictPairsWithOptions_sort_cleanup
#print axioms encodeDictPairsWithOptions_non_sort_no_allocs
#print axioms encodeDictPairsWithOptions_indented_no_end_on_error
#print axioms encodeDictPairsWithOptions_special_no_end_on_error
#print axioms witness_encodeDictPairsWithOptions

end Zjson.Theory.ZigSubset.Encoder
