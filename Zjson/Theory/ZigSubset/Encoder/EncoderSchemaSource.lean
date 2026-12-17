/-
Source-level denotations for the schema-revalidation and MRO attribute-probe
slices of `python/src/zigolean_json_ext.zig` (`typeCacheSchemaValid` and
`typeMroHasAttr`).

The slices are pinned by exact text and SHA-256 digest.  The models follow the
source branch order: the pointer-identity test, the date/datetime/time/uuid
exemption from dictionary checks, the dictionary pointer/version checks, the
enum fast-schema MRO hash check, and the dataclass fields-version and slots-hash
checks.  `typeDictVersion` and `enumMroHash` are explicit observations; the
CPython dictionary/MRO pointer and version layout reads remain the X3/X4
boundary.  The MRO probe walks the tuple in order, releases each acquired base
dictionary through the loop-body `defer`, clears pending errors on every source
path that does so, and stops at the first found attribute or failed probe.

`Encoder.Checks` verifies the pinned source anchors and digest shapes.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.CPython.AdapterTraversalSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.CPython

/-! ## Pinned source slices -/

/-- Exact text of `typeCacheSchemaValid` (`python/src/zigolean_json_ext.zig:1953-1973`),
sha256 `fafe23bc5ec2b54712c773b2db42af373d77c097a97c5419729b3a5b02af97eb`. -/
def typeCacheSchemaValidSourceText : String :=
  "inline fn typeCacheSchemaValid(cache: *TypeCache, ty: *PyTypeObject) bool {\n" ++
  "    if (cache.ty_ptr != ty) return false;\n" ++
  "    switch (cache.kind) {\n" ++
  "        .date, .datetime, .time, .uuid => {},\n" ++
  "        else => {\n" ++
  "            if (cache.dict_ptr != ty.tp_dict) return false;\n" ++
  "            if (typeDictVersion(ty.tp_dict) != cache.dict_version) return false;\n" ++
  "        },\n" ++
  "    }\n" ++
  "    if (cache.kind == .enum_member and cache.enum_fast) {\n" ++
  "        if (enumMroHash(ty) != cache.enum_schema_hash) return false;\n" ++
  "    }\n" ++
  "    if (cache.kind == .dataclass) {\n" ++
  "        if (cache.fields) |field_dict| {\n" ++
  "            if (typeDictVersion(field_dict) != cache.fields_version) return false;\n" ++
  "        }\n" ++
  "        if (cache.dataclass_slots and\n" ++
  "            enumMroHash(ty) != cache.dataclass_schema_hash) return false;\n" ++
  "    }\n" ++
  "    return true;\n" ++
  "}\n"

def typeCacheSchemaValidSha256 : String :=
  "fafe23bc5ec2b54712c773b2db42af373d77c097a97c5419729b3a5b02af97eb"

/-- Exact text of `typeMroHasAttr` (`python/src/zigolean_json_ext.zig:2278-2296`),
sha256 `1f2c1e8010f2812cd37291df6da5281f01d4a72f55e49b43c705f99f3905a332`. -/
def typeMroHasAttrSourceText : String :=
  "fn typeMroHasAttr(ty: *PyTypeObject, name: [*:0]const u8) bool {\n" ++
  "    const mro = ty.tp_mro orelse return false;\n" ++
  "    const n = PyTuple_Size(mro);\n" ++
  "    if (n <= 0) return false;\n" ++
  "    var i: isize = 0;\n" ++
  "    while (i < n) : (i += 1) {\n" ++
  "        const base_obj = PyTuple_GetItem(mro, i) orelse return false;\n" ++
  "        const base: *PyTypeObject = @ptrCast(@alignCast(base_obj));\n" ++
  "        const base_dict = PyType_GetDict(base) orelse {\n" ++
  "            PyErr_Clear();\n" ++
  "            return false;\n" ++
  "        };\n" ++
  "        defer Py_DecRef(base_dict);\n" ++
  "        const found = PyDict_GetItemString(base_dict, name);\n" ++
  "        if (PyErr_Occurred() != null) PyErr_Clear();\n" ++
  "        if (found != null) return true;\n" ++
  "    }\n" ++
  "    return false;\n" ++
  "}\n"

def typeMroHasAttrSha256 : String :=
  "1f2c1e8010f2812cd37291df6da5281f01d4a72f55e49b43c705f99f3905a332"

theorem typeCacheSchemaValid_pin_shape :
    typeCacheSchemaValidSha256.length = 64 := by decide

theorem typeMroHasAttr_pin_shape :
    typeMroHasAttrSha256.length = 64 := by decide

/-! ## Schema validation -/

/-- Abstract observations for the `TypeCache` schema predicate.  Pointer
identity, dictionary versions, and the two MRO-hash call results are the
CPython 3.12 layout boundary observations. -/
structure TypeCacheSchemaObs where
  tyPtrEq : Bool
  kind : AdapterKind
  dictPtrEq : Bool
  dictVersion : Nat
  cachedDictVersion : Nat
  enumFast : Bool
  mroHash : Nat
  cachedEnumSchemaHash : Nat
  fieldsPresent : Bool
  fieldsVersion : Nat
  cachedFieldsVersion : Nat
  dataclassSlots : Bool
  cachedDataclassSchemaHash : Nat
deriving Repr, DecidableEq

/-- Exact branch model of `typeCacheSchemaValid`. -/
def typeCacheSchemaValidSource (o : TypeCacheSchemaObs) : Bool :=
  if !o.tyPtrEq then false
  else if !(match o.kind with
            | .date | .datetime | .time | .uuid => true
            | _ => o.dictPtrEq && (o.dictVersion == o.cachedDictVersion)) then false
  else if o.kind == .enumMember && o.enumFast &&
          o.mroHash != o.cachedEnumSchemaHash then false
  else if o.kind == .dataclass &&
          ((o.fieldsPresent && o.fieldsVersion != o.cachedFieldsVersion) ||
           (o.dataclassSlots && o.mroHash != o.cachedDataclassSchemaHash)) then false
  else true

theorem typeCacheSchemaValid_source_denotation (o : TypeCacheSchemaObs) :
    typeCacheSchemaValidSource o = true ↔
      o.tyPtrEq = true ∧
      (match o.kind with
       | .date | .datetime | .time | .uuid => True
       | _ => o.dictPtrEq = true ∧ o.dictVersion = o.cachedDictVersion) ∧
      ¬ (o.kind = .enumMember ∧ o.enumFast = true ∧
         o.mroHash ≠ o.cachedEnumSchemaHash) ∧
      ¬ (o.kind = .dataclass ∧
         ((o.fieldsPresent = true ∧ o.fieldsVersion ≠ o.cachedFieldsVersion) ∨
          (o.dataclassSlots = true ∧
           o.mroHash ≠ o.cachedDataclassSchemaHash))) := by
  unfold typeCacheSchemaValidSource
  cases o.kind with
  | date | datetime | time | uuid =>
      cases o.tyPtrEq <;> simp_all
  | other =>
      cases o.tyPtrEq <;> cases o.dictPtrEq <;>
        by_cases hdv : o.dictVersion = o.cachedDictVersion <;> simp_all
  | enumMember =>
      cases o.tyPtrEq <;> cases o.dictPtrEq <;> cases o.enumFast <;>
        by_cases hdv : o.dictVersion = o.cachedDictVersion <;>
        by_cases hmro : o.mroHash = o.cachedEnumSchemaHash <;> simp_all
  | dataclass =>
      cases o.tyPtrEq <;> cases o.dictPtrEq <;>
        cases o.fieldsPresent <;> cases o.dataclassSlots <;>
        by_cases hdv : o.dictVersion = o.cachedDictVersion <;>
        by_cases hfver : o.fieldsVersion = o.cachedFieldsVersion <;>
        by_cases hdmro : o.mroHash = o.cachedDataclassSchemaHash <;> simp_all

theorem typeCacheSchemaValid_ty_ptr_mismatch (o : TypeCacheSchemaObs)
    (h : o.tyPtrEq = false) :
    typeCacheSchemaValidSource o = false := by
  simp [typeCacheSchemaValidSource, h]

theorem typeCacheSchemaValid_exempt_kind_valid (o : TypeCacheSchemaObs)
    (hptr : o.tyPtrEq = true)
    (hkind : o.kind = .date ∨ o.kind = .datetime ∨ o.kind = .time ∨ o.kind = .uuid) :
    typeCacheSchemaValidSource o = true := by
  rcases hkind with hk | hk | hk | hk <;>
    simp [typeCacheSchemaValidSource, hptr, hk]

/-! ## MRO attribute probe -/

/-- Per-MRO-entry observations for `typeMroHasAttr`. -/
structure MroBaseObs where
  tupleItemPresent : Bool
  dictAcquired : Bool
  dictId : Nat
  found : Bool
  errorAfterLookup : Bool
deriving Repr, DecidableEq

/-- Abstract observations for the MRO attribute walk. -/
structure MroHasAttrObs where
  mroPresent : Bool
  mroSize : Int
  baseAt : Nat → MroBaseObs

/-- Observable result plus the source's per-iteration reference/error side
effects. -/
structure MroHasAttrOutcome where
  result : Bool
  iterations : Nat
  dictAcquired : List Nat
  dictReleased : List Nat
  errorClears : Nat
deriving Repr, DecidableEq

/-- The source loop body over the tuple entries in order. -/
def typeMroHasAttrLoop (o : MroHasAttrObs) : List Nat → MroHasAttrOutcome
  | [] => { result := false, iterations := 0, dictAcquired := [],
            dictReleased := [], errorClears := 0 }
  | i :: rest =>
      let b := o.baseAt i
      if b.tupleItemPresent = false then
        { result := false, iterations := 1, dictAcquired := [],
          dictReleased := [], errorClears := 0 }
      else if b.dictAcquired = false then
        { result := false, iterations := 1, dictAcquired := [],
          dictReleased := [], errorClears := 1 }
      else
        let clears := if b.errorAfterLookup then 1 else 0
        if b.found then
          { result := true, iterations := 1,
            dictAcquired := [b.dictId], dictReleased := [b.dictId],
            errorClears := clears }
        else
          let r := typeMroHasAttrLoop o rest
          { result := r.result,
            iterations := 1 + r.iterations,
            dictAcquired := b.dictId :: r.dictAcquired,
            dictReleased := b.dictId :: r.dictReleased,
            errorClears := clears + r.errorClears }

/-- Exact branch model of `typeMroHasAttr`. -/
def typeMroHasAttrSource (o : MroHasAttrObs) : MroHasAttrOutcome :=
  if o.mroPresent = false then
    { result := false, iterations := 0, dictAcquired := [],
      dictReleased := [], errorClears := 0 }
  else if o.mroSize ≤ 0 then
    { result := false, iterations := 0, dictAcquired := [],
      dictReleased := [], errorClears := 0 }
  else
    typeMroHasAttrLoop o (List.range o.mroSize.toNat)

private theorem typeMroHasAttrLoop_releases (o : MroHasAttrObs) :
    ∀ l : List Nat,
      (typeMroHasAttrLoop o l).dictReleased =
        (typeMroHasAttrLoop o l).dictAcquired := by
  intro l
  induction l with
  | nil => rfl
  | cons i rest ih =>
      simp only [typeMroHasAttrLoop]
      by_cases htp : (o.baseAt i).tupleItemPresent = false
      · simp [htp]
      · by_cases hda : (o.baseAt i).dictAcquired = false
        · simp [htp, hda]
        · by_cases hf : (o.baseAt i).found = true
          · simp [htp, hda, hf]
          · simp [htp, hda, hf, ih]

theorem typeMroHasAttr_source_denotation (o : MroHasAttrObs) :
    typeMroHasAttrSource o =
      if o.mroPresent = false then
        { result := false, iterations := 0, dictAcquired := [],
          dictReleased := [], errorClears := 0 }
      else if o.mroSize ≤ 0 then
        { result := false, iterations := 0, dictAcquired := [],
          dictReleased := [], errorClears := 0 }
      else
        typeMroHasAttrLoop o (List.range o.mroSize.toNat) := by
  rfl

theorem typeMroHasAttr_releases_acquisitions (o : MroHasAttrObs) :
    (typeMroHasAttrSource o).dictReleased =
      (typeMroHasAttrSource o).dictAcquired := by
  unfold typeMroHasAttrSource
  by_cases hm : o.mroPresent = false
  · simp [hm]
  · by_cases hs : o.mroSize ≤ 0
    · simp [hm, hs]
    · simp [hm, hs, typeMroHasAttrLoop_releases]

/-! ## Non-vacuity witnesses -/

theorem witness_typeCacheSchemaValid :
    let base : TypeCacheSchemaObs :=
      { tyPtrEq := true, kind := .dataclass, dictPtrEq := true,
        dictVersion := 1, cachedDictVersion := 1, enumFast := false,
        mroHash := 7, cachedEnumSchemaHash := 7, fieldsPresent := true,
        fieldsVersion := 3, cachedFieldsVersion := 3, dataclassSlots := true,
        cachedDataclassSchemaHash := 7 }
    typeCacheSchemaValidSource base = true ∧
      typeCacheSchemaValidSource { base with kind := .date, dictPtrEq := false, dictVersion := 2 } = true ∧
      typeCacheSchemaValidSource { base with tyPtrEq := false } = false ∧
      typeCacheSchemaValidSource { base with dictVersion := 2 } = false ∧
      typeCacheSchemaValidSource { base with kind := .enumMember, enumFast := true, mroHash := 8 } = false ∧
      typeCacheSchemaValidSource { base with cachedFieldsVersion := 4 } = false ∧
      typeCacheSchemaValidSource { base with cachedDataclassSchemaHash := 8 } = false := by
  simp [typeCacheSchemaValidSource]

theorem witness_typeMroHasAttr :
    let base : MroHasAttrObs :=
      { mroPresent := true, mroSize := 2,
        baseAt := fun i =>
          if i = 0 then
            { tupleItemPresent := true, dictAcquired := true, dictId := 10,
              found := false, errorAfterLookup := true }
          else
            { tupleItemPresent := true, dictAcquired := true, dictId := 11,
              found := true, errorAfterLookup := false } }
    let missBase : MroBaseObs :=
      { tupleItemPresent := true, dictAcquired := false, dictId := 12,
        found := false, errorAfterLookup := false }
    let missDict := { base with mroSize := 1, baseAt := fun _ => missBase }
    (typeMroHasAttrSource base).result = true ∧
      (typeMroHasAttrSource base).iterations = 2 ∧
      (typeMroHasAttrSource base).dictAcquired = [10, 11] ∧
      (typeMroHasAttrSource base).dictReleased = [10, 11] ∧
      (typeMroHasAttrSource base).errorClears = 1 ∧
      (typeMroHasAttrSource missDict).result = false ∧
      (typeMroHasAttrSource missDict).dictReleased = [] ∧
      (typeMroHasAttrSource missDict).errorClears = 1 := by
  decide

#print axioms typeCacheSchemaValid_pin_shape
#print axioms typeMroHasAttr_pin_shape
#print axioms typeCacheSchemaValid_source_denotation
#print axioms typeCacheSchemaValid_ty_ptr_mismatch
#print axioms typeCacheSchemaValid_exempt_kind_valid
#print axioms typeMroHasAttr_source_denotation
#print axioms typeMroHasAttr_releases_acquisitions
#print axioms witness_typeCacheSchemaValid
#print axioms witness_typeMroHasAttr

end Zjson.Theory.ZigSubset.Encoder
