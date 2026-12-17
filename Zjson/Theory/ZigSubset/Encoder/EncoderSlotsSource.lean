/-
Source-level denotations for `encodeSlotsDataclassAt` and the leading
`dataclass_slots` branch of `encodeDataclassAt` in
`python/src/zigolean_json_ext.zig`.

The `encodeSlotsDataclassAt` slice is pinned by exact text and SHA-256 digest;
the `encodeDataclassAt` pin is the existing `AdapterTraversalSource` pin.  The
slots model follows the source phases: the stack/heap pair-buffer choice and
both allocation failures before the capture cleanup defer, slot capture in
index order with null-slot skips and `Py_IncRef` key-then-value ordering, the
`reserveItems` and `beginObjectAt` calls, the indent branch's non-unicode key
refusal and missing-span refusal, the plain entry loop, the final
`endObjectAt`, and the paired key/value `Py_DecRef` cleanup on every exit after
capture.  Raw object memory at `slot_fields[i].offset`, `unicodeSpan`, and the
entry-writer outcomes are explicit X3/X4 observations.

The full dataclass model adds the leading `ctx.type_cache.dataclass_slots`
dispatch and preserves the existing `encodeDataclassAtSource` as the fallback
model; the entry `notePython(ctx)` call runs only on that fallback.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.CPython.AdapterTraversalSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.CPython

/-! ## Pinned source slices -/

/-- Exact text of `encodeSlotsDataclassAt` (`python/src/zigolean_json_ext.zig:2475-2540`),
sha256 `f312b53f3f61c6d8e93bcf862671a5bf605db0275d374e49ebba7f49d0809184`. -/
def encodeSlotsDataclassAtSourceText : String :=
  "fn encodeSlotsDataclassAt(\n" ++
  "    comptime mode: Walk,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  ") EncodeFailure!void {\n" ++
  "    const cache = &ctx.type_cache;\n" ++
  "    const total = cache.slot_count;\n" ++
  "    const StackPair = struct { name: *PyObject, value: *PyObject };\n" ++
  "    var stack_pairs: [16]StackPair = undefined;\n" ++
  "    var pairs: [*]StackPair = &stack_pairs;\n" ++
  "    var heap_raw: ?*anyopaque = null;\n" ++
  "    defer if (heap_raw) |raw| free(raw);\n" ++
  "    if (total > stack_pairs.len) {\n" ++
  "        const bytes = std.math.mul(usize, total, @sizeOf(StackPair)) catch\n" ++
  "            return error.NoMemory;\n" ++
  "        heap_raw = malloc(bytes) orelse return error.NoMemory;\n" ++
  "        pairs = @ptrCast(@alignCast(heap_raw.?));\n" ++
  "    }\n" ++
  "    var count: usize = 0;\n" ++
  "    defer {\n" ++
  "        var i: usize = 0;\n" ++
  "        while (i < count) : (i += 1) {\n" ++
  "            Py_DecRef(pairs[i].name);\n" ++
  "            Py_DecRef(pairs[i].value);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    if (cache.slot_fields) |slot_fields| {\n" ++
  "        const raw_obj: [*]const u8 = @ptrCast(obj);\n" ++
  "        var i: usize = 0;\n" ++
  "        while (i < total) : (i += 1) {\n" ++
  "            const value = @as(\n" ++
  "                *align(1) const ?*PyObject,\n" ++
  "                @ptrCast(raw_obj + slot_fields[i].offset),\n" ++
  "            ).* orelse continue;\n" ++
  "            Py_IncRef(slot_fields[i].name);\n" ++
  "            Py_IncRef(value);\n" ++
  "            pairs[count] = .{ .name = slot_fields[i].name, .value = value };\n" ++
  "            count += 1;\n" ++
  "        }\n" ++
  "    }\n" ++
  "    try reserveItems(ctx, c, count, reserve_per_map_entry);\n" ++
  "    const pretty = mode == .options;\n" ++
  "    try ctx.enc.beginObjectAt(c, obj, pretty);\n" ++
  "    var first = true;\n" ++
  "    if (comptime mode == .options) {\n" ++
  "        if (ctx.enc.opts.indent_2) {\n" ++
  "            var i: usize = 0;\n" ++
  "            while (i < count) : (i += 1) {\n" ++
  "                const name = pairs[i].name;\n" ++
  "                if (!isType(name, @ptrCast(&PyUnicode_Type))) {\n" ++
  "                    setOffender(ctx, name);\n" ++
  "                    return error.NonStringKey;\n" ++
  "                }\n" ++
  "                const span = unicodeSpan(name) orelse return error.PyFailure;\n" ++
  "                try encodeEntryTextIndented(ctx, c, &first, span, pairs[i].value);\n" ++
  "            }\n" ++
  "            return ctx.enc.endObjectAt(c, pretty);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i < count) : (i += 1) {\n" ++
  "        try encodeEntryPlain(mode, ctx, c, &first, pairs[i].name, pairs[i].value);\n" ++
  "    }\n" ++
  "    return ctx.enc.endObjectAt(c, pretty);\n" ++
  "}\n"

def encodeSlotsDataclassAtSha256 : String :=
  "f312b53f3f61c6d8e93bcf862671a5bf605db0275d374e49ebba7f49d0809184"

theorem encodeSlotsDataclassAt_pin_shape :
    encodeSlotsDataclassAtSha256.length = 64 := by decide

theorem encodeDataclassAt_pin_shape :
    Zjson.CPython.encodeDataclassAtSha256.length = 64 := by decide

/-! ## Slots-dataclass source model -/

/-- One `cache.slot_fields[i]` observation: the field name object, the raw
instance offset the source reads through, and the resulting nullable slot
value. -/
structure SlotFieldObs where
  nameId : Nat
  offset : Nat
  value : Option Nat
deriving Repr, DecidableEq

/-- Key-text observations used by the indent branch for a captured field name. -/
structure SlotKeyObs where
  nameText : String
  isUnicode : Bool
  span : Option (List UInt8)
deriving Repr, DecidableEq

/-- Abstract observations for `encodeSlotsDataclassAt`. -/
structure SlotsDataclassObs where
  total : Nat
  hasSlotFields : Bool
  slotAt : Nat → SlotFieldObs
  keyAt : Nat → SlotKeyObs
  heapMulOk : Bool
  heapMallocOk : Bool
  reserve : Nat → Except SourceError Unit
  beginObject : Bool → Except SourceError Unit
  indent2 : Bool
  writeIndented : List UInt8 → Nat → Except SourceError Unit
  writePlain : Bool → Nat → Nat → Except SourceError Unit
  endObject : Bool → Except SourceError Unit

/-- One captured stack/heap pair. -/
structure SlotPairRef where
  nameId : Nat
  value : Nat
deriving Repr, DecidableEq

/-- Observable outcome including the capture and deferred-release side effects. -/
structure SlotsDataclassOutcome where
  result : Except SourceError Unit
  heapAllocated : Bool
  heapFreed : Bool
  incRefs : List Nat
  decRefs : List Nat
  captured : List SlotPairRef
  beginCalled : Bool
  endCalled : Bool
  indentUsed : Bool
  plainUsed : Bool
  offender : Option Nat
  entriesWritten : Nat
deriving Repr

private def slotCaptureAux (o : SlotsDataclassObs) :
    List Nat → List SlotPairRef
  | [] => []
  | i :: rest =>
      match (o.slotAt i).value with
      | none => slotCaptureAux o rest
      | some v =>
          { nameId := (o.slotAt i).nameId, value := v } ::
            slotCaptureAux o rest

private def slotCapturePairs (o : SlotsDataclassObs) : List SlotPairRef :=
  if o.hasSlotFields then slotCaptureAux o (List.range o.total) else []

private def slotPairRefs : List SlotPairRef → List Nat
  | [] => []
  | p :: rest => p.nameId :: p.value :: slotPairRefs rest

private def slotsNoMemoryOutcome : SlotsDataclassOutcome :=
  { result := .error .noMemory, heapAllocated := false, heapFreed := false,
    incRefs := [], decRefs := [], captured := [], beginCalled := false,
    endCalled := false, indentUsed := false, plainUsed := false,
    offender := none, entriesWritten := 0 }

private structure SlotsBodyResult where
  result : Except SourceError Unit
  endCalled : Bool
  offender : Option Nat
  entriesWritten : Nat
deriving Repr

private def slotsIndentLoop (modeOptions : Bool) (o : SlotsDataclassObs) :
    List SlotPairRef → Nat → SlotsBodyResult
  | [], n =>
      { result := o.endObject modeOptions, endCalled := true,
        offender := none, entriesWritten := n }
  | p :: rest, n =>
      let k := o.keyAt p.nameId
      if k.isUnicode = false then
        { result := .error (.nonStringKey k.nameText), endCalled := false,
          offender := some p.nameId, entriesWritten := n }
      else
        match k.span with
        | none =>
            { result := .error .pyFailure, endCalled := false,
              offender := none, entriesWritten := n }
        | some span =>
            match o.writeIndented span p.value with
            | .error e =>
                { result := .error e, endCalled := false,
                  offender := none, entriesWritten := n }
            | .ok () => slotsIndentLoop modeOptions o rest (n + 1)

private def slotsPlainLoop (modeOptions : Bool) (o : SlotsDataclassObs) :
    List SlotPairRef → Nat → SlotsBodyResult
  | [], n =>
      { result := o.endObject modeOptions, endCalled := true,
        offender := none, entriesWritten := n }
  | p :: rest, n =>
      match o.writePlain modeOptions p.nameId p.value with
      | .error e =>
          { result := .error e, endCalled := false,
            offender := none, entriesWritten := n }
      | .ok () => slotsPlainLoop modeOptions o rest (n + 1)

private def slotsOutcomeFromBody
    (heapAllocated : Bool) (pairs : List SlotPairRef) (incRefs : List Nat)
    (beginCalled : Bool) (indentUsed : Bool) (plainUsed : Bool)
    (b : SlotsBodyResult) : SlotsDataclassOutcome :=
  { result := b.result, heapAllocated := heapAllocated,
    heapFreed := heapAllocated, incRefs := incRefs, decRefs := incRefs,
    captured := pairs, beginCalled := beginCalled,
    endCalled := b.endCalled, indentUsed := indentUsed,
    plainUsed := plainUsed, offender := b.offender,
    entriesWritten := b.entriesWritten }

private def slotsAfterAlloc (modeOptions : Bool) (o : SlotsDataclassObs)
    (heapAllocated : Bool) : SlotsDataclassOutcome :=
  let pairs := slotCapturePairs o
  let incRefs := slotPairRefs pairs
  match o.reserve pairs.length with
  | .error e =>
      { result := .error e, heapAllocated := heapAllocated,
        heapFreed := heapAllocated, incRefs := incRefs, decRefs := incRefs,
        captured := pairs, beginCalled := false, endCalled := false,
        indentUsed := false, plainUsed := false, offender := none,
        entriesWritten := 0 }
  | .ok () =>
      match o.beginObject modeOptions with
      | .error e =>
          { result := .error e, heapAllocated := heapAllocated,
            heapFreed := heapAllocated, incRefs := incRefs,
            decRefs := incRefs, captured := pairs, beginCalled := true,
            endCalled := false, indentUsed := false, plainUsed := false,
            offender := none, entriesWritten := 0 }
      | .ok () =>
          if modeOptions = true ∧ o.indent2 = true then
            let b := slotsIndentLoop modeOptions o pairs 0
            slotsOutcomeFromBody heapAllocated pairs incRefs true true false b
          else
            let b := slotsPlainLoop modeOptions o pairs 0
            slotsOutcomeFromBody heapAllocated pairs incRefs true false true b

/-- Exact branch model of `encodeSlotsDataclassAt`. -/
def encodeSlotsDataclassAtSource (modeOptions : Bool)
    (o : SlotsDataclassObs) : SlotsDataclassOutcome :=
  if o.total > 16 then
    if o.heapMulOk = false then
      slotsNoMemoryOutcome
    else if o.heapMallocOk = false then
      slotsNoMemoryOutcome
    else
      slotsAfterAlloc modeOptions o true
  else
    slotsAfterAlloc modeOptions o false

theorem encodeSlotsDataclassAt_source_denotation (modeOptions : Bool)
    (o : SlotsDataclassObs) :
    encodeSlotsDataclassAtSource modeOptions o =
      if o.total > 16 then
        if o.heapMulOk = false then
          slotsNoMemoryOutcome
        else if o.heapMallocOk = false then
          slotsNoMemoryOutcome
        else
          slotsAfterAlloc modeOptions o true
      else
        slotsAfterAlloc modeOptions o false := by
  rfl

private theorem slotsAfterAlloc_cleanup (modeOptions : Bool) (o : SlotsDataclassObs)
    (heapAllocated : Bool) :
    let r := slotsAfterAlloc modeOptions o heapAllocated
    r.heapFreed = r.heapAllocated ∧ r.decRefs = r.incRefs := by
  unfold slotsAfterAlloc
  dsimp only
  cases hres : o.reserve (slotCapturePairs o).length with
  | error e => simp [slotsOutcomeFromBody]
  | ok _ =>
      cases hbeg : o.beginObject modeOptions with
      | error e => simp [slotsOutcomeFromBody]
      | ok _ =>
          by_cases hcond : modeOptions = true ∧ o.indent2 = true
          · simp [hcond, slotsOutcomeFromBody]
          · simp [hcond, slotsOutcomeFromBody]

theorem encodeSlotsDataclassAt_cleanup (modeOptions : Bool)
    (o : SlotsDataclassObs) :
    let r := encodeSlotsDataclassAtSource modeOptions o
    r.heapFreed = r.heapAllocated ∧ r.decRefs = r.incRefs := by
  unfold encodeSlotsDataclassAtSource
  by_cases ht : o.total > 16
  · rw [if_pos ht]
    by_cases hm : o.heapMulOk = false
    · rw [if_pos hm]; simp [slotsNoMemoryOutcome]
    · rw [if_neg hm]
      by_cases hm2 : o.heapMallocOk = false
      · rw [if_pos hm2]; simp [slotsNoMemoryOutcome]
      · rw [if_neg hm2]; exact slotsAfterAlloc_cleanup modeOptions o true
  · rw [if_neg ht]
    exact slotsAfterAlloc_cleanup modeOptions o false

/-! ## Dataclass dispatch with the leading slots branch -/

/-- Observations for the full `encodeDataclassAt` entry, composing the leading
`dataclass_slots` branch with the existing fallback observation record. -/
structure DataclassAtFullObs where
  modeOptions : Bool
  dataclassSlots : Bool
  slotsObs : SlotsDataclassObs
  fallback : DataclassAtObs

/-- Observable result of the leading branch dispatch.  `entryNotePythonCalls`
counts only the entry `notePython(ctx)` call before the dict/temp probe; the
temporary-slot-loop `notePython` calls are excluded from this count and remain
outside this outcome within the existing fallback loop abstraction. -/
structure DataclassAtFullOutcome where
  result : Except SourceError Unit
  slotsBranch : Bool
  entryNotePythonCalls : Nat
deriving Repr

/-- Exact branch model of `encodeDataclassAt`'s leading slots branch. -/
def encodeDataclassAtFullSource (o : DataclassAtFullObs) :
    DataclassAtFullOutcome :=
  if o.dataclassSlots then
    let r := encodeSlotsDataclassAtSource o.modeOptions o.slotsObs
    { result := r.result, slotsBranch := true, entryNotePythonCalls := 0 }
  else
    { result := encodeDataclassAtSource o.fallback,
      slotsBranch := false, entryNotePythonCalls := 1 }

theorem encodeDataclassAtFull_source_denotation (o : DataclassAtFullObs) :
    (encodeDataclassAtFullSource o).slotsBranch = o.dataclassSlots ∧
      (encodeDataclassAtFullSource o).entryNotePythonCalls =
        (if o.dataclassSlots then 0 else 1) ∧
      (encodeDataclassAtFullSource o).result =
        (if o.dataclassSlots then
           (encodeSlotsDataclassAtSource o.modeOptions o.slotsObs).result
         else encodeDataclassAtSource o.fallback) := by
  by_cases h : o.dataclassSlots <;> simp [encodeDataclassAtFullSource, h]

/-! ## Non-vacuity witnesses -/

private def okRefillSlots : Nat → Except SourceError Unit := fun _ => .ok ()

private theorem slots_range_18 :
    List.range 18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] := by
  decide

private theorem slots_range_0 : List.range 0 = [] := by decide

theorem witness_encodeSlotsDataclassAt :
    let keyOk : Nat → SlotKeyObs := fun _ =>
      { nameText := "field", isUnicode := true, span := some [102] }
    let base : SlotsDataclassObs :=
      { total := 18, hasSlotFields := true,
        slotAt := fun i =>
          if i = 0 then
            { nameId := 1, offset := 16, value := some 101 }
          else if i = 1 then
            { nameId := 2, offset := 24, value := none }
          else if i = 2 then
            { nameId := 3, offset := 32, value := some 102 }
          else
            { nameId := 0, offset := 0, value := none },
        keyAt := keyOk, heapMulOk := true, heapMallocOk := true,
        reserve := okRefillSlots, beginObject := fun _ => .ok (),
        indent2 := true, writeIndented := fun _ _ => .ok (),
        writePlain := fun _ _ _ => .ok (), endObject := fun _ => .ok () }
    let badKeyAt : Nat → SlotKeyObs := fun i =>
      if i = 3 then
        { nameText := "bad", isUnicode := false, span := none }
      else keyOk i
    let lowTotal := { base with total := 17, heapMallocOk := false }
    let badBase := { base with keyAt := badKeyAt }
    let plainBase := { base with indent2 := false }
    let r := encodeSlotsDataclassAtSource true base
    r.result = .ok () ∧ r.heapAllocated = true ∧ r.heapFreed = true ∧
      r.captured.length = 2 ∧ r.incRefs = [1, 101, 3, 102] ∧
      r.decRefs = r.incRefs ∧ r.beginCalled = true ∧ r.endCalled = true ∧
      r.indentUsed = true ∧ r.plainUsed = false ∧
      r.offender = none ∧ r.entriesWritten = 2 ∧
      (encodeSlotsDataclassAtSource true lowTotal).result =
        .error .noMemory ∧
      (encodeSlotsDataclassAtSource true lowTotal).incRefs = [] ∧
      (encodeSlotsDataclassAtSource true lowTotal).heapFreed = false ∧
      (encodeSlotsDataclassAtSource true badBase).result =
        .error (.nonStringKey "bad") ∧
      (encodeSlotsDataclassAtSource true badBase).offender = some 3 ∧
      (encodeSlotsDataclassAtSource true badBase).entriesWritten = 1 ∧
      (encodeSlotsDataclassAtSource true badBase).decRefs = [1, 101, 3, 102] ∧
      (encodeSlotsDataclassAtSource false plainBase).result = .ok () ∧
      (encodeSlotsDataclassAtSource false plainBase).plainUsed = true := by
  dsimp only
  simp [encodeSlotsDataclassAtSource, slotsAfterAlloc, slotsIndentLoop,
    slotsPlainLoop, slotsOutcomeFromBody, slotCapturePairs, slotCaptureAux,
    slotPairRefs, slots_range_18, okRefillSlots, slotsNoMemoryOutcome]

theorem witness_encodeDataclassAtFull :
    let keyOk : Nat → SlotKeyObs := fun _ =>
      { nameText := "field", isUnicode := true, span := some [102] }
    let slotsObs : SlotsDataclassObs :=
      { total := 0, hasSlotFields := false,
        slotAt := fun _ => { nameId := 0, offset := 0, value := none },
        keyAt := keyOk, heapMulOk := true, heapMallocOk := true,
        reserve := okRefillSlots, beginObject := fun _ => .ok (),
        indent2 := false, writeIndented := fun _ _ => .ok (),
        writePlain := fun _ _ _ => .ok (), endObject := fun _ => .ok () }
    let fallback : DataclassAtObs :=
      { offenderName := "Thing", dictAttr := some 1, dictAttrIsDict := true,
        attrErrorMatches := true, tempCreated := true, fieldsNext := [],
        fieldAttr := fun _ => .missingAttribute, setItemOk := fun _ => true,
        dictMembersOutcome := .ok (), tempMembersOutcome := .ok () }
    let tempFallback : DataclassAtObs :=
      { offenderName := "Thing", dictAttr := none, dictAttrIsDict := false,
        attrErrorMatches := true, tempCreated := true, fieldsNext := [some 1],
        fieldAttr := fun _ => .present 2, setItemOk := fun _ => true,
        dictMembersOutcome := .ok (), tempMembersOutcome := .ok () }
    (encodeDataclassAtFullSource
      { modeOptions := true, dataclassSlots := true, slotsObs := slotsObs,
        fallback := fallback }).slotsBranch = true ∧
      (encodeDataclassAtFullSource
        { modeOptions := true, dataclassSlots := true, slotsObs := slotsObs,
          fallback := fallback }).entryNotePythonCalls = 0 ∧
      (encodeDataclassAtFullSource
        { modeOptions := true, dataclassSlots := true, slotsObs := slotsObs,
          fallback := fallback }).result = .ok () ∧
      (encodeDataclassAtFullSource
        { modeOptions := true, dataclassSlots := false, slotsObs := slotsObs,
          fallback := fallback }).slotsBranch = false ∧
      (encodeDataclassAtFullSource
        { modeOptions := true, dataclassSlots := false, slotsObs := slotsObs,
          fallback := fallback }).entryNotePythonCalls = 1 ∧
      (encodeDataclassAtFullSource
        { modeOptions := true, dataclassSlots := false, slotsObs := slotsObs,
          fallback := fallback }).result = .ok () ∧
      (encodeDataclassAtFullSource
        { modeOptions := true, dataclassSlots := false, slotsObs := slotsObs,
          fallback := tempFallback }).entryNotePythonCalls = 1 ∧
      (encodeDataclassAtFullSource
        { modeOptions := true, dataclassSlots := false, slotsObs := slotsObs,
          fallback := tempFallback }).result = .ok () := by
  dsimp only
  simp [encodeDataclassAtFullSource, encodeDataclassAtSource,
    encodeSlotsDataclassAtSource, slotsAfterAlloc, slotsPlainLoop,
    slotsOutcomeFromBody, slotCapturePairs, slotCaptureAux, slotPairRefs,
    slots_range_0, okRefillSlots, dataclassTempLoop]

#print axioms encodeSlotsDataclassAt_pin_shape
#print axioms encodeDataclassAt_pin_shape
#print axioms encodeSlotsDataclassAt_source_denotation
#print axioms encodeSlotsDataclassAt_cleanup
#print axioms encodeDataclassAtFull_source_denotation
#print axioms witness_encodeSlotsDataclassAt
#print axioms witness_encodeDataclassAtFull

end Zjson.Theory.ZigSubset.Encoder
