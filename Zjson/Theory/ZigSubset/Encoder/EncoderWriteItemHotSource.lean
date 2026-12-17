/-
Source-level denotation for the hot-type/schema-validation branch of
`writeItemCursor` in `python/src/zigolean_json_ext.zig`.

The full function is already pinned by `CPython.ContainerCapabilitySource` as
`writeItemCursorSourceText` with digest `writeItemCursorSha256`; this module
reuses that pin and the existing `WriteItemObs`/`writeItemCursorSource` tail
model.  The model follows the source order: the exact-long check first, then
the nonzero hot-type-address gate, the type-address comparison with non-null
type, schema revalidation only for enum/dataclass hot kinds, the invalid-schema
side effects (hot address cleared, epoch incremented modulo 2^64) falling
through to the tail, the enum fast path, the dataclass capability then
nullable-fields gates, and the existing tail model for every other path.
Schema observations come from `EncoderSchemaSource`; dataclass dispatch comes
from `EncoderSlotsSource`.  CPython type-object/address, epoch word, and
fast-enum/dataclass call outcomes remain explicit observations.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.CPython.AdapterTraversalSource
import Zjson.CPython.ContainerCapabilitySource
import Zjson.Theory.ZigSubset.Encoder.EncoderSchemaSource
import Zjson.Theory.ZigSubset.Encoder.EncoderSlotsSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.CPython

theorem writeItemCursor_pin_shape :
    Zjson.CPython.writeItemCursorSha256.length = 64 := by decide

/-! ## Model -/

/-- Observations for the hot-type branch plus the existing tail observation
record. -/
structure WriteItemHotObs where
  modeOptions : Bool
  isLong : Bool
  writeIntOutcome : Except SourceError Unit
  hotTyAddr : Nat
  epoch : Nat
  objTypePresent : Bool
  objTypeAddr : Nat
  hotKind : AdapterKind
  schemaObs : TypeCacheSchemaObs
  pythonCapable : Bool
  fieldsPresent : Bool
  fastEnumOutcome : Bool → Except SourceError Unit
  dataclassObs : DataclassAtFullObs
  tail : WriteItemObs

/-- Observable result of the hot-type branch including its cache side effects. -/
structure WriteItemHotOutcome where
  result : Except SourceError Unit
  hotMatched : Bool
  schemaChecked : Bool
  schemaValid : Bool
  hotAddrOut : Nat
  epochOut : Nat
  epochIncremented : Bool
  usedFastEnum : Bool
  usedDataclass : Bool
  tailCalled : Bool
deriving Repr

private def writeItemHotTailResult (o : WriteItemHotObs) :
    Except SourceError Unit :=
  writeItemCursorSource { o.tail with isLong := false }

/-- Exact branch model of the hot-type portion of `writeItemCursor`. -/
def writeItemHotSource (o : WriteItemHotObs) : WriteItemHotOutcome :=
  if o.isLong then
    { result := o.writeIntOutcome, hotMatched := false,
      schemaChecked := false, schemaValid := true,
      hotAddrOut := o.hotTyAddr, epochOut := o.epoch,
      epochIncremented := false, usedFastEnum := false,
      usedDataclass := false, tailCalled := false }
  else if o.hotTyAddr ≠ 0 ∧ o.objTypePresent ∧ o.objTypeAddr = o.hotTyAddr then
    let schemaChecked := o.hotKind = .enumMember ∨ o.hotKind = .dataclass
    let schemaValid :=
      if schemaChecked then typeCacheSchemaValidSource o.schemaObs else true
    if schemaChecked ∧ schemaValid = false then
      { result := writeItemHotTailResult o, hotMatched := true,
        schemaChecked := true, schemaValid := false, hotAddrOut := 0,
        epochOut := (o.epoch + 1) % 2^64, epochIncremented := true,
        usedFastEnum := false, usedDataclass := false, tailCalled := true }
    else if o.hotKind = .enumMember then
      { result := o.fastEnumOutcome o.modeOptions, hotMatched := true,
        schemaChecked := true, schemaValid := true,
        hotAddrOut := o.hotTyAddr, epochOut := o.epoch,
        epochIncremented := false, usedFastEnum := true,
        usedDataclass := false, tailCalled := false }
    else if o.hotKind = .dataclass then
      let result :=
        if o.pythonCapable = false then .error .needsSnapshot
        else if o.fieldsPresent = false then .error .pyFailure
        else (encodeDataclassAtFullSource
          { o.dataclassObs with modeOptions := o.modeOptions }).result
      { result := result, hotMatched := true, schemaChecked := true,
        schemaValid := true, hotAddrOut := o.hotTyAddr,
        epochOut := o.epoch, epochIncremented := false,
        usedFastEnum := false, usedDataclass := true, tailCalled := false }
    else
      { result := writeItemHotTailResult o, hotMatched := true,
        schemaChecked := schemaChecked, schemaValid := true,
        hotAddrOut := o.hotTyAddr, epochOut := o.epoch,
        epochIncremented := false, usedFastEnum := false,
        usedDataclass := false, tailCalled := true }
  else
    { result := writeItemHotTailResult o, hotMatched := false,
      schemaChecked := false, schemaValid := true,
      hotAddrOut := o.hotTyAddr, epochOut := o.epoch,
      epochIncremented := false, usedFastEnum := false,
      usedDataclass := false, tailCalled := true }

theorem writeItemHot_source_denotation (o : WriteItemHotObs) :
    writeItemHotSource o =
      (if o.isLong then
        { result := o.writeIntOutcome, hotMatched := false,
          schemaChecked := false, schemaValid := true,
          hotAddrOut := o.hotTyAddr, epochOut := o.epoch,
          epochIncremented := false, usedFastEnum := false,
          usedDataclass := false, tailCalled := false }
      else if o.hotTyAddr ≠ 0 ∧ o.objTypePresent ∧ o.objTypeAddr = o.hotTyAddr then
        let schemaChecked := o.hotKind = .enumMember ∨ o.hotKind = .dataclass
        let schemaValid :=
          if schemaChecked then typeCacheSchemaValidSource o.schemaObs else true
        if schemaChecked ∧ schemaValid = false then
          { result := writeItemHotTailResult o, hotMatched := true,
            schemaChecked := true, schemaValid := false, hotAddrOut := 0,
            epochOut := (o.epoch + 1) % 2^64, epochIncremented := true,
            usedFastEnum := false, usedDataclass := false, tailCalled := true }
        else if o.hotKind = .enumMember then
          { result := o.fastEnumOutcome o.modeOptions, hotMatched := true,
            schemaChecked := true, schemaValid := true,
            hotAddrOut := o.hotTyAddr, epochOut := o.epoch,
            epochIncremented := false, usedFastEnum := true,
            usedDataclass := false, tailCalled := false }
        else if o.hotKind = .dataclass then
          let result :=
            if o.pythonCapable = false then .error .needsSnapshot
            else if o.fieldsPresent = false then .error .pyFailure
            else (encodeDataclassAtFullSource
              { o.dataclassObs with modeOptions := o.modeOptions }).result
          { result := result, hotMatched := true, schemaChecked := true,
            schemaValid := true, hotAddrOut := o.hotTyAddr,
            epochOut := o.epoch, epochIncremented := false,
            usedFastEnum := false, usedDataclass := true, tailCalled := false }
        else
          { result := writeItemHotTailResult o, hotMatched := true,
            schemaChecked := schemaChecked, schemaValid := true,
            hotAddrOut := o.hotTyAddr, epochOut := o.epoch,
            epochIncremented := false, usedFastEnum := false,
            usedDataclass := false, tailCalled := true }
      else
        { result := writeItemHotTailResult o, hotMatched := false,
          schemaChecked := false, schemaValid := true,
          hotAddrOut := o.hotTyAddr, epochOut := o.epoch,
          epochIncremented := false, usedFastEnum := false,
          usedDataclass := false, tailCalled := true }) := by
  rfl

theorem writeItemHot_epoch_characterization (o : WriteItemHotObs) :
    (writeItemHotSource o).epochIncremented =
      ((¬ o.isLong) ∧
        (o.hotTyAddr ≠ 0 ∧ o.objTypePresent ∧ o.objTypeAddr = o.hotTyAddr) ∧
        (o.hotKind = .enumMember ∨ o.hotKind = .dataclass) ∧
        typeCacheSchemaValidSource o.schemaObs = false) ∧
      ((writeItemHotSource o).epochIncremented = true →
        (writeItemHotSource o).hotAddrOut = 0 ∧
          (writeItemHotSource o).epochOut = (o.epoch + 1) % 2^64 ∧
          (writeItemHotSource o).tailCalled = true) := by
  by_cases hlong : o.isLong = true
  · simp [writeItemHotSource, hlong]
  · have hln : ¬ (o.isLong = true) := hlong
    by_cases hmatch : o.hotTyAddr ≠ 0 ∧ o.objTypePresent ∧ o.objTypeAddr = o.hotTyAddr
    · by_cases hsv : typeCacheSchemaValidSource o.schemaObs = false <;>
        cases hk : o.hotKind <;> simp_all [writeItemHotSource]
    · simp [writeItemHotSource, hln, hmatch]

theorem writeItemHot_long (o : WriteItemHotObs) (h : o.isLong = true) :
    (writeItemHotSource o).result = o.writeIntOutcome ∧
      (writeItemHotSource o).hotMatched = false ∧
      (writeItemHotSource o).tailCalled = false ∧
      (writeItemHotSource o).epochOut = o.epoch ∧
      (writeItemHotSource o).hotAddrOut = o.hotTyAddr := by
  simp [writeItemHotSource, h]

theorem writeItemHot_schema_invalid_resets (o : WriteItemHotObs)
    (hlong : o.isLong = false)
    (hmatch : o.hotTyAddr ≠ 0 ∧ o.objTypePresent ∧ o.objTypeAddr = o.hotTyAddr)
    (hkind : o.hotKind = .enumMember ∨ o.hotKind = .dataclass)
    (hinvalid : typeCacheSchemaValidSource o.schemaObs = false) :
    (writeItemHotSource o).hotMatched = true ∧
      (writeItemHotSource o).schemaChecked = true ∧
      (writeItemHotSource o).schemaValid = false ∧
      (writeItemHotSource o).hotAddrOut = 0 ∧
      (writeItemHotSource o).epochOut = (o.epoch + 1) % 2^64 ∧
      (writeItemHotSource o).epochIncremented = true ∧
      (writeItemHotSource o).usedFastEnum = false ∧
      (writeItemHotSource o).usedDataclass = false ∧
      (writeItemHotSource o).tailCalled = true ∧
      (writeItemHotSource o).result = writeItemHotTailResult o := by
  rcases hkind with hk | hk <;>
    simp [writeItemHotSource, hlong, hmatch, hinvalid, hk]

theorem writeItemHot_dataclass_gates (o : WriteItemHotObs)
    (hlong : o.isLong = false)
    (hmatch : o.hotTyAddr ≠ 0 ∧ o.objTypePresent ∧ o.objTypeAddr = o.hotTyAddr)
    (hkind : o.hotKind = .dataclass)
    (hvalid : typeCacheSchemaValidSource o.schemaObs = true) :
    (writeItemHotSource o).hotMatched = true ∧
      (writeItemHotSource o).usedDataclass = true ∧
      (writeItemHotSource o).tailCalled = false ∧
      (o.pythonCapable = false →
        (writeItemHotSource o).result = .error .needsSnapshot) ∧
      (o.pythonCapable = true → o.fieldsPresent = false →
        (writeItemHotSource o).result = .error .pyFailure) ∧
      (o.pythonCapable = true → o.fieldsPresent = true →
        (writeItemHotSource o).result =
          (encodeDataclassAtFullSource
            { o.dataclassObs with modeOptions := o.modeOptions }).result) := by
  by_cases hp : o.pythonCapable = true
  · by_cases hf : o.fieldsPresent = true
    · simp [writeItemHotSource, hlong, hmatch, hkind, hvalid, hp, hf]
    · have hff : o.fieldsPresent = false := by
        cases hfv : o.fieldsPresent <;> simp_all
      simp [writeItemHotSource, hlong, hmatch, hkind, hvalid, hp, hf]
  · have hpf : o.pythonCapable = false := by
      cases hpv : o.pythonCapable <;> simp_all
    simp [writeItemHotSource, hlong, hmatch, hkind, hvalid, hp]

/-! ## Non-vacuity witnesses -/

private def witnessTail : WriteItemObs :=
  { isLong := false, writeIntOutcome := .ok (), isUnicode := false,
    unicodeSpan := none, putStringOutcome := .ok (), isList := false,
    isTuple := false, itemSize := 0, guardDepth := 0,
    listItemsPresent := false, beginArrayOutcome := .ok (),
    endArrayOutcome := .ok (), arrayNestedOutcome := .ok (),
    isDict := false, dictUsed := 0, dictNestedOutcome := .ok (),
    isNone := true, isBool := false, isFloat := false,
    floatOutcome := .ok (), adapterOutcome := .ok () }

private def okSlotsE7 : Nat → Except SourceError Unit := fun _ => .ok ()

private def witnessSchema : TypeCacheSchemaObs :=
  { tyPtrEq := true, kind := .dataclass, dictPtrEq := true,
    dictVersion := 1, cachedDictVersion := 1, enumFast := false,
    mroHash := 7, cachedEnumSchemaHash := 7, fieldsPresent := true,
    fieldsVersion := 3, cachedFieldsVersion := 3, dataclassSlots := false,
    cachedDataclassSchemaHash := 7 }

private def witnessDataclassFull : DataclassAtFullObs :=
  { modeOptions := false, dataclassSlots := false,
    slotsObs :=
      { total := 0, hasSlotFields := false,
        slotAt := fun _ => { nameId := 0, offset := 0, value := none },
        keyAt := fun _ => { nameText := "x", isUnicode := true, span := none },
        heapMulOk := true, heapMallocOk := true,
        reserve := okSlotsE7, beginObject := fun _ => .ok (),
        indent2 := false, writeIndented := fun _ _ => .ok (),
        writePlain := fun _ _ _ => .ok (), endObject := fun _ => .ok () },
    fallback :=
      { offenderName := "Thing", dictAttr := some 1,
        dictAttrIsDict := true, attrErrorMatches := true,
        tempCreated := true, fieldsNext := [],
        fieldAttr := fun _ => .missingAttribute,
        setItemOk := fun _ => true,
        dictMembersOutcome := .ok (), tempMembersOutcome := .ok () } }

theorem witness_writeItemHotSource :
    let base : WriteItemHotObs :=
      { modeOptions := true, isLong := false, writeIntOutcome := .ok (),
        hotTyAddr := 100, epoch := 5, objTypePresent := true,
        objTypeAddr := 100, hotKind := .enumMember, schemaObs := witnessSchema,
        pythonCapable := true, fieldsPresent := true,
        fastEnumOutcome := fun _ => .ok (),
        dataclassObs := witnessDataclassFull, tail := witnessTail }
    (writeItemHotSource { base with isLong := true }).result = .ok () ∧
      (writeItemHotSource { base with isLong := true }).tailCalled = false ∧
      (writeItemHotSource base).usedFastEnum = true ∧
      (writeItemHotSource base).result = .ok () ∧
      (writeItemHotSource
        { base with schemaObs := { witnessSchema with tyPtrEq := false } }).hotAddrOut = 0 ∧
      (writeItemHotSource
        { base with schemaObs := { witnessSchema with tyPtrEq := false } }).epochOut = 6 ∧
      (writeItemHotSource
        { base with schemaObs := { witnessSchema with tyPtrEq := false } }).epochIncremented =
        true ∧
      (writeItemHotSource
        { base with schemaObs := { witnessSchema with tyPtrEq := false } }).tailCalled =
        true ∧
      (writeItemHotSource
        { base with schemaObs := { witnessSchema with tyPtrEq := false } }).result =
        .ok () ∧
      (writeItemHotSource
        { base with hotKind := .dataclass }).usedDataclass = true ∧
      (writeItemHotSource
        { base with hotKind := .dataclass }).result = .ok () ∧
      (writeItemHotSource
        { base with hotKind := .dataclass, pythonCapable := false }).result =
        .error .needsSnapshot ∧
      (writeItemHotSource
        { base with hotKind := .dataclass, fieldsPresent := false }).result =
        .error .pyFailure ∧
      (writeItemHotSource
        { base with objTypeAddr := 200 }).hotMatched = false ∧
      (writeItemHotSource
        { base with objTypeAddr := 200 }).tailCalled = true ∧
      (writeItemHotSource
        { base with objTypeAddr := 200 }).result = .ok () := by
  dsimp only
  simp [writeItemHotSource, writeItemHotTailResult, writeItemCursorSource,
    witnessTail, witnessSchema, witnessDataclassFull,
    typeCacheSchemaValidSource, encodeDataclassAtFullSource,
    encodeDataclassAtSource]

#print axioms writeItemCursor_pin_shape
#print axioms writeItemHot_source_denotation
#print axioms writeItemHot_epoch_characterization
#print axioms writeItemHot_long
#print axioms writeItemHot_schema_invalid_resets
#print axioms writeItemHot_dataclass_gates
#print axioms witness_writeItemHotSource

end Zjson.Theory.ZigSubset.Encoder
