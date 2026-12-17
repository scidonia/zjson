/-
Source-level denotation of the shipped adapter traversal
`encodeAdapter`/`encodeAdapterAt` and the UUID, Enum and dataclass branches in
`python/src/zigolean_json_ext.zig`.

The slices are pinned by exact text and SHA-256 digest.  The models follow the
source branch order: the `encodeAdapter` room/refill pair; the adapter-kind
switch with the datetime/dataclass/default `NeedsSnapshot` gates, the
no-default `UnsupportedType` refusal before any capability test, the default
recursion-depth limit after capability, and the default-call null refusal;
`encodeUuidAt`'s fast value, capability gate, attribute lookup and string
fallback; `encodeEnumAt`'s fast value, capability gate, attribute lookup and
guard push; and `encodeDataclassAt`'s `__dict__`/slots/temporary-dict loop.

All CPython attribute, capsule, string and call operations and the temporal /
UUID textual formatting are abstract observations on the records below: the
CPython 3.12 x86-64 ABI, interpreter call semantics and Zig compiler lowering
remain external (X3/X4/X5).  No byte-level temporal or UUID text refinement is
claimed here, and no `RefinesSource` instance is claimed for the whole walk.
-/
import Zjson.CPython.Options
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.Theory.ZigSubset.Encoder.CursorSource
import Zjson.Theory.ZigSubset.Encoder.OptionsSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

open Zjson.Theory.ZigSubset.Encoder

/-- A continuation or observed source result that never reports the
`NeedsSnapshot` retry signal itself.  The capability-gate theorems assume the
surrounding CPython/helper observations satisfy this; the direct gate branches
are then the only sources of `NeedsSnapshot`. -/
def NoNeedsSnapshotContinuation {α : Type} (e : Except SourceError α) : Prop :=
  ∀ err, e = .error err → err ≠ .needsSnapshot

/-! ## Pinned source text -/

/-- Exact text of `dateTimeHasTz`
(`python/src/zigolean_json_ext.zig:1731-1734`),
sha256 `9918317d7696a56b888be0ac981ad141f340544123bdd9330f8e32aa79ef636c`. -/
def dateTimeHasTzSourceText : String :=
  "inline fn dateTimeHasTz(obj: *PyObject) bool {\n" ++
  "    const raw: [*]const u8 = @ptrCast(obj);\n" ++
  "    return raw[24] != 0;\n" ++
  "}\n"

def dateTimeHasTzSha256 : String :=
  "9918317d7696a56b888be0ac981ad141f340544123bdd9330f8e32aa79ef636c"

/-- Exact text of `encodeUuidAt`
(`python/src/zigolean_json_ext.zig:2019-2037`),
sha256 `fc5896da2337172a8bf59fdb77f34d03116eed5bb645b917aeaed317f892efaf`. -/
def encodeUuidAtSourceText : String :=
  "fn encodeUuidAt(ctx: *EncodeCtx, c: *json_encode.Cursor, obj: *PyObject) EncodeFailure!void {\n" ++
  "    if (uuidFastValue(obj)) |value| {\n" ++
  "        writeUuidQuoted(c, value);\n" ++
  "        return;\n" ++
  "    }\n" ++
  "    if (!ctx.python_capable) return error.NeedsSnapshot;\n" ++
  "    notePython(ctx);\n" ++
  "    if (try uuidAttrValue(obj)) |value| {\n" ++
  "        writeUuidQuoted(c, value);\n" ++
  "        return;\n" ++
  "    }\n" ++
  "    notePython(ctx);\n" ++
  "    const text = PyObject_Str(obj) orelse return error.PyFailure;\n" ++
  "    defer Py_DecRef(text);\n" ++
  "    var len: isize = 0;\n" ++
  "    const p = PyUnicode_AsUTF8AndSize(text, &len) orelse return error.PyFailure;\n" ++
  "    if (len < 0) return error.PyFailure;\n" ++
  "    return c.putString(p[0..@intCast(len)]);\n" ++
  "}\n"

def encodeUuidAtSha256 : String :=
  "fc5896da2337172a8bf59fdb77f34d03116eed5bb645b917aeaed317f892efaf"

/-- Exact text of `encodeEnumAt`
(`python/src/zigolean_json_ext.zig:2178-2196`),
sha256 `1279755d8aa2a5ab81fce893a1bbd414d9685b94b4ac8812d07166d479fc5e91`. -/
def encodeEnumAtSourceText : String :=
  "fn encodeEnumAt(\n" ++
  "    comptime mode: Walk,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  ") EncodeFailure!void {\n" ++
  "    var value: ?*PyObject = null;\n" ++
  "    if (ctx.type_cache.enum_fast) value = try enumFastValue(obj);\n" ++
  "    if (value == null) {\n" ++
  "        if (!ctx.python_capable) return error.NeedsSnapshot;\n" ++
  "        notePython(ctx);\n" ++
  "        value = getAttrNamed(obj, name_value, \"value\") orelse return error.PyFailure;\n" ++
  "    }\n" ++
  "    const member_value = value.?;\n" ++
  "    defer Py_DecRef(member_value);\n" ++
  "    _ = try ctx.enc.guard.push(obj);\n" ++
  "    defer ctx.enc.guard.pop();\n" ++
  "    return writeValueCursor(mode, ctx, c, member_value);\n" ++
  "}\n"

def encodeEnumAtSha256 : String :=
  "1279755d8aa2a5ab81fce893a1bbd414d9685b94b4ac8812d07166d479fc5e91"

/-- Exact text of `encodeDataclassAt`
(`python/src/zigolean_json_ext.zig:2542-2588`),
sha256 `318fd19b9373e3b7e16f668c344f919edc99b765e2a8cc237c9264b47b14e102`. -/
def encodeDataclassAtSourceText : String :=
  "fn encodeDataclassAt(\n" ++
  "    comptime mode: Walk,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  "    fields: *PyObject,\n" ++
  ") EncodeFailure!void {\n" ++
  "    if (ctx.type_cache.dataclass_slots) {\n" ++
  "        return encodeSlotsDataclassAt(mode, ctx, c, obj);\n" ++
  "    }\n" ++
  "    notePython(ctx);\n" ++
  "    const dict_attr = getAttrNamed(obj, name_dict, \"__dict__\");\n" ++
  "    if (dict_attr) |dict| {\n" ++
  "        defer Py_DecRef(dict);\n" ++
  "        if (!isType(dict, @ptrCast(&PyDict_Type))) {\n" ++
  "            setOffender(ctx, obj);\n" ++
  "            return error.UnsupportedType;\n" ++
  "        }\n" ++
  "        return encodeDataclassMembersAt(mode, ctx, c, obj, dict);\n" ++
  "    }\n" ++
  "    if (PyErr_ExceptionMatches(PyExc_AttributeError) == 0) return error.PyFailure;\n" ++
  "    PyErr_Clear();\n" ++
  "    // A slots instance has no `__dict__`: collect the set fields into a\n" ++
  "    // temporary exact dict in definition order.\n" ++
  "    Py_IncRef(fields);\n" ++
  "    defer Py_DecRef(fields);\n" ++
  "    const temp = PyDict_New() orelse return error.PyFailure;\n" ++
  "    defer Py_DecRef(temp);\n" ++
  "    var pos: isize = 0;\n" ++
  "    var name: ?*PyObject = null;\n" ++
  "    var ignored: ?*PyObject = null;\n" ++
  "    while (PyDict_Next(fields, &pos, &name, &ignored) != 0) {\n" ++
  "        const field_name = name orelse return error.PyFailure;\n" ++
  "        notePython(ctx);\n" ++
  "        const value = PyObject_GetAttr(obj, field_name) orelse {\n" ++
  "            if (PyErr_ExceptionMatches(PyExc_AttributeError) != 0) {\n" ++
  "                PyErr_Clear();\n" ++
  "                continue;\n" ++
  "            }\n" ++
  "            return error.PyFailure;\n" ++
  "        };\n" ++
  "        const rc = PyDict_SetItem(temp, field_name, value);\n" ++
  "        Py_DecRef(value);\n" ++
  "        if (rc != 0) return error.PyFailure;\n" ++
  "    }\n" ++
  "    return encodeDataclassMembersAt(mode, ctx, c, obj, temp);\n" ++
  "}\n"

def encodeDataclassAtSha256 : String :=
  "318fd19b9373e3b7e16f668c344f919edc99b765e2a8cc237c9264b47b14e102"

/-- Exact text of `encodeAdapter`
(`python/src/zigolean_json_ext.zig:2631-2636`),
sha256 `b826d6e0ec3eea06d417ef8ce4aa37401495607bab6b268b3e2452ef3bf3052a`. -/
def encodeAdapterSourceText : String :=
  "fn encodeAdapter(comptime mode: Walk, ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {\n" ++
  "    var c = json_encode.Cursor.init(&ctx.enc.buf);\n" ++
  "    if (c.room() < json_encode.scalar_room) try c.refill(512);\n" ++
  "    try encodeAdapterAt(mode, ctx, &c, obj);\n" ++
  "    c.sync();\n" ++
  "}\n"

def encodeAdapterSha256 : String :=
  "b826d6e0ec3eea06d417ef8ce4aa37401495607bab6b268b3e2452ef3bf3052a"

/-- Exact text of `encodeAdapterAt`
(`python/src/zigolean_json_ext.zig:2642-2694`),
sha256 `58fdab8b3b94f07f92e7e9089ea16208c1af6e3427121bc4a82b3567ded713dc`. -/
def encodeAdapterAtSourceText : String :=
  "fn encodeAdapterAt(\n" ++
  "    comptime mode: Walk,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    obj: *PyObject,\n" ++
  ") EncodeFailure!void {\n" ++
  "    const kind = try adapterKind(ctx, obj);\n" ++
  "    switch (kind) {\n" ++
  "        .date => {\n" ++
  "            try writeTemporalQuoted(c, obj, .date);\n" ++
  "            return;\n" ++
  "        },\n" ++
  "        .datetime => {\n" ++
  "            const aware = dateTimeHasTz(obj);\n" ++
  "            if (aware and !ctx.python_capable) return error.NeedsSnapshot;\n" ++
  "            if (aware) notePython(ctx);\n" ++
  "            try writeTemporalQuoted(c, obj, .datetime);\n" ++
  "            return;\n" ++
  "        },\n" ++
  "        .time => {\n" ++
  "            try writeTemporalQuoted(c, obj, .time);\n" ++
  "            return;\n" ++
  "        },\n" ++
  "        .uuid => return encodeUuidAt(ctx, c, obj),\n" ++
  "        .enum_member => return encodeEnumAt(mode, ctx, c, obj),\n" ++
  "        .dataclass => {\n" ++
  "            if (!ctx.python_capable) return error.NeedsSnapshot;\n" ++
  "            const fields = ctx.type_cache.fields orelse return error.PyFailure;\n" ++
  "            return encodeDataclassAt(mode, ctx, c, obj, fields);\n" ++
  "        },\n" ++
  "        .other => {},\n" ++
  "    }\n" ++
  "\n" ++
  "    const default = ctx.default orelse {\n" ++
  "        setOffender(ctx, obj);\n" ++
  "        return error.UnsupportedType;\n" ++
  "    };\n" ++
  "    if (!ctx.python_capable) return error.NeedsSnapshot;\n" ++
  "    if (ctx.default_depth >= 255) return error.DefaultRecursionLimit;\n" ++
  "    ctx.default_depth += 1;\n" ++
  "    defer ctx.default_depth -= 1;\n" ++
  "    notePython(ctx);\n" ++
  "    var call_args = [1]?*PyObject{obj};\n" ++
  "    const result = PyObject_Vectorcall(default, &call_args, 1, null) orelse {\n" ++
  "        // orjson swallows whatever the callback raised, including a\n" ++
  "        // BaseException, and reports the original object's type.\n" ++
  "        PyErr_Clear();\n" ++
  "        setOffender(ctx, obj);\n" ++
  "        return error.UnsupportedType;\n" ++
  "    };\n" ++
  "    defer Py_DecRef(result);\n" ++
  "    return writeValueCursor(mode, ctx, c, result);\n" ++
  "}\n"

def encodeAdapterAtSha256 : String :=
  "58fdab8b3b94f07f92e7e9089ea16208c1af6e3427121bc4a82b3567ded713dc"

theorem adapterTraversalSource_pin_shape :
    dateTimeHasTzSourceText.length > 0 ∧
    dateTimeHasTzSha256.length = 64 ∧
    encodeUuidAtSourceText.length > 0 ∧
    encodeUuidAtSha256.length = 64 ∧
    encodeEnumAtSourceText.length > 0 ∧
    encodeEnumAtSha256.length = 64 ∧
    encodeDataclassAtSourceText.length > 0 ∧
    encodeDataclassAtSha256.length = 64 ∧
    encodeAdapterSourceText.length > 0 ∧
    encodeAdapterSha256.length = 64 ∧
    encodeAdapterAtSourceText.length > 0 ∧
    encodeAdapterAtSha256.length = 64 := by
  refine ⟨?_, by decide, ?_, by decide, ?_, by decide,
    ?_, by decide, ?_, by decide, ?_, by decide⟩
  · simp only [dateTimeHasTzSourceText, String.length_append]
    have h : ("inline fn dateTimeHasTz(obj: *PyObject) bool {\n").length > 0 := by decide
    omega
  · simp only [encodeUuidAtSourceText, String.length_append]
    have h : ("fn encodeUuidAt(ctx: *EncodeCtx, c: *json_encode.Cursor, obj: *PyObject) EncodeFailure!void {\n").length > 0 := by decide
    omega
  · simp only [encodeEnumAtSourceText, String.length_append]
    have h : ("fn encodeEnumAt(\n").length > 0 := by decide
    omega
  · simp only [encodeDataclassAtSourceText, String.length_append]
    have h : ("fn encodeDataclassAt(\n").length > 0 := by decide
    omega
  · simp only [encodeAdapterSourceText, String.length_append]
    have h : ("fn encodeAdapter(comptime mode: Walk, ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {\n").length > 0 := by decide
    omega
  · simp only [encodeAdapterAtSourceText, String.length_append]
    have h : ("fn encodeAdapterAt(\n").length > 0 := by decide
    omega

/-! ## Models -/

inductive AdapterKind
  | other | date | datetime | time | uuid | enumMember | dataclass
deriving Repr, DecidableEq

/-- `dateTimeHasTz` reads the `hastzinfo` byte at offset 24. -/
def dateTimeHasTzSource (hastzinfoByte : UInt8) : Bool :=
  hastzinfoByte ≠ 0

theorem dateTimeHasTz_source_denotation :
    ∀ b : UInt8, dateTimeHasTzSource b = (b ≠ 0) := by
  intro b
  simp [dateTimeHasTzSource]

structure EncodeAdapterObs where
  room : Nat
  refill : Except SourceError Unit
  body : Except SourceError Unit
deriving Repr

def encodeAdapterSource (o : EncodeAdapterObs) : Except SourceError Unit :=
  if o.room < scalarRoom then
    match o.refill with
    | .error e => .error e
    | .ok () => o.body
  else o.body

structure AdapterAtObs where
  adapterKind : Except SourceError AdapterKind
  dateTimeTz : Bool
  pythonCapable : Bool
  offenderName : String
  dateOutcome : Except SourceError Unit
  datetimeOutcome : Except SourceError Unit
  timeOutcome : Except SourceError Unit
  uuidOutcome : Except SourceError Unit
  enumOutcome : Except SourceError Unit
  dataclassFieldsPresent : Bool
  dataclassOutcome : Except SourceError Unit
  defaultPresent : Bool
  defaultDepth : Nat
  defaultCallResult : Option Nat
  defaultResultOutcome : Except SourceError Unit
deriving Repr

def AdapterAtObs.NoNeedsSnapshotContinuation (o : AdapterAtObs) : Prop :=
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.adapterKind ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.dateOutcome ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.datetimeOutcome ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.timeOutcome ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.uuidOutcome ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.enumOutcome ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.dataclassOutcome ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.defaultResultOutcome

def encodeAdapterAtSource (o : AdapterAtObs) : Except SourceError Unit :=
  match o.adapterKind with
  | .error e => .error e
  | .ok .date => o.dateOutcome
  | .ok .datetime =>
      if o.dateTimeTz = true ∧ o.pythonCapable = false then
        .error .needsSnapshot
      else o.datetimeOutcome
  | .ok .time => o.timeOutcome
  | .ok .uuid => o.uuidOutcome
  | .ok .enumMember => o.enumOutcome
  | .ok .dataclass =>
      if o.pythonCapable = false then .error .needsSnapshot
      else if o.dataclassFieldsPresent = false then .error .pyFailure
      else o.dataclassOutcome
  | .ok .other =>
      if o.defaultPresent = false then .error (.unsupportedType o.offenderName)
      else if o.pythonCapable = false then .error .needsSnapshot
      else if 255 ≤ o.defaultDepth then .error .defaultRecursionLimit
      else match o.defaultCallResult with
        | none => .error (.unsupportedType o.offenderName)
        | some _ => o.defaultResultOutcome

structure UuidAtObs where
  uuidFast : Option Nat
  fastWrite : Nat → Except SourceError Unit
  pythonCapable : Bool
  uuidAttr : Except SourceError (Option Nat)
  attrWrite : Nat → Except SourceError Unit
  strResult : Option Nat
  utf8Result : Option (Nat × Int)
  putString : Nat → Except SourceError Unit

def UuidAtObs.NoNeedsSnapshotContinuation (o : UuidAtObs) : Prop :=
  (∀ v, _root_.Zjson.CPython.NoNeedsSnapshotContinuation (o.fastWrite v)) ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.uuidAttr ∧
  (∀ v, _root_.Zjson.CPython.NoNeedsSnapshotContinuation (o.attrWrite v)) ∧
  (∀ n, _root_.Zjson.CPython.NoNeedsSnapshotContinuation (o.putString n))

def encodeUuidAtSource (o : UuidAtObs) : Except SourceError Unit :=
  match o.uuidFast with
  | some v => o.fastWrite v
  | none =>
      if o.pythonCapable = false then .error .needsSnapshot
      else match o.uuidAttr with
        | .error e => .error e
        | .ok (some v) => o.attrWrite v
        | .ok none =>
            match o.strResult with
            | none => .error .pyFailure
            | some _ =>
                match o.utf8Result with
                | none => .error .pyFailure
                | some (_, len) =>
                    if len < 0 then .error .pyFailure
                    else o.putString len.toNat

structure EnumAtObs where
  enumFast : Bool
  fastValue : Except SourceError (Option Nat)
  pythonCapable : Bool
  attrValue : Option Nat
  guardPush : Except SourceError Unit
  writeValue : Except SourceError Unit
deriving Repr

def EnumAtObs.NoNeedsSnapshotContinuation (o : EnumAtObs) : Prop :=
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.fastValue ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.guardPush ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.writeValue

def encodeEnumAtSource (o : EnumAtObs) : Except SourceError Unit :=
  let initial : Except SourceError (Option Nat) :=
    if o.enumFast then o.fastValue else .ok none
  match initial with
  | .error e => .error e
  | .ok (some _) =>
      match o.guardPush with
      | .error e => .error e
      | .ok () => o.writeValue
  | .ok none =>
      if o.pythonCapable = false then .error .needsSnapshot
      else match o.attrValue with
        | none => .error .pyFailure
        | some _ =>
            match o.guardPush with
            | .error e => .error e
            | .ok () => o.writeValue

inductive FieldAttrObs
  | missingAttribute
  | failure
  | present (obj : Nat)
deriving Repr, DecidableEq

/-- The `dataclass_slots` fast branch in `encodeDataclassAt` is outside this
observation record; its exact resolver and `encodeSlotsDataclassAt` walls are
recorded as R8 rows in `Encoder.RefinementWalls`. -/
structure DataclassAtObs where
  offenderName : String
  dictAttr : Option Nat
  dictAttrIsDict : Bool
  attrErrorMatches : Bool
  tempCreated : Bool
  fieldsNext : List (Option Nat)
  fieldAttr : Nat → FieldAttrObs
  setItemOk : Nat → Bool
  dictMembersOutcome : Except SourceError Unit
  tempMembersOutcome : Except SourceError Unit

def DataclassAtObs.NoNeedsSnapshotContinuation (o : DataclassAtObs) : Prop :=
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.dictMembersOutcome ∧
  _root_.Zjson.CPython.NoNeedsSnapshotContinuation o.tempMembersOutcome

def dataclassTempLoop (o : DataclassAtObs) :
    List (Option Nat) → Except SourceError Unit
  | [] => o.tempMembersOutcome
  | none :: _ => .error .pyFailure
  | some field :: rest =>
      match o.fieldAttr field with
      | .missingAttribute => dataclassTempLoop o rest
      | .failure => .error .pyFailure
      | .present _ =>
          if o.setItemOk field then dataclassTempLoop o rest
          else .error .pyFailure

def encodeDataclassAtSource (o : DataclassAtObs) : Except SourceError Unit :=
  match o.dictAttr with
  | some _ =>
      if o.dictAttrIsDict then o.dictMembersOutcome
      else .error (.unsupportedType o.offenderName)
  | none =>
      if o.attrErrorMatches = false then .error .pyFailure
      else if o.tempCreated = false then .error .pyFailure
      else dataclassTempLoop o o.fieldsNext

def adapterKindOf : AdapterObj → Option AdapterKind
  | .date _ _ _ => some .date
  | .datetime _ _ _ _ _ _ _ _ => some .datetime
  | .time _ _ _ _ _ => some .time
  | .uuid _ => some .uuid
  | .enum _ => some .enumMember
  | .dataclass _ => some .dataclass
  | .unsupported _ => some .other
  | .numpy => none

def dispatchKind (cfg : DumpsConfig) (k : AdapterKind) (name : String) :
    DispatchOutcome :=
  match k with
  | .date | .datetime | .time | .uuid | .enumMember | .dataclass => .adapter
  | .other =>
      if cfg.defaultPresent then .callDefault
      else .refuse (.unsupportedType name)

theorem encodeAdapter_source_denotation (o : EncodeAdapterObs) :
    encodeAdapterSource o =
      if o.room < scalarRoom then
        match o.refill with
        | .error e => .error e
        | .ok () => o.body
      else o.body := rfl

theorem encodeAdapterAt_source_denotation (o : AdapterAtObs) :
    encodeAdapterAtSource o =
      match o.adapterKind with
      | .error e => .error e
      | .ok .date => o.dateOutcome
      | .ok .datetime =>
          if o.dateTimeTz = true ∧ o.pythonCapable = false then .error .needsSnapshot
          else o.datetimeOutcome
      | .ok .time => o.timeOutcome
      | .ok .uuid => o.uuidOutcome
      | .ok .enumMember => o.enumOutcome
      | .ok .dataclass =>
          if o.pythonCapable = false then .error .needsSnapshot
          else if o.dataclassFieldsPresent = false then .error .pyFailure
          else o.dataclassOutcome
      | .ok .other =>
          if o.defaultPresent = false then .error (.unsupportedType o.offenderName)
          else if o.pythonCapable = false then .error .needsSnapshot
          else if 255 ≤ o.defaultDepth then .error .defaultRecursionLimit
          else match o.defaultCallResult with
            | none => .error (.unsupportedType o.offenderName)
            | some _ => o.defaultResultOutcome := rfl

theorem encodeUuidAt_source_denotation (o : UuidAtObs) :
    encodeUuidAtSource o =
      match o.uuidFast with
      | some v => o.fastWrite v
      | none =>
          if o.pythonCapable = false then .error .needsSnapshot
          else match o.uuidAttr with
            | .error e => .error e
            | .ok (some v) => o.attrWrite v
            | .ok none =>
                match o.strResult with
                | none => .error .pyFailure
                | some _ =>
                    match o.utf8Result with
                    | none => .error .pyFailure
                    | some (_, len) =>
                        if len < 0 then .error .pyFailure
                        else o.putString len.toNat := rfl

theorem encodeEnumAt_source_denotation (o : EnumAtObs) :
    encodeEnumAtSource o =
      let initial : Except SourceError (Option Nat) :=
        if o.enumFast then o.fastValue else .ok none
      match initial with
      | .error e => .error e
      | .ok (some _) =>
          match o.guardPush with
          | .error e => .error e
          | .ok () => o.writeValue
      | .ok none =>
          if o.pythonCapable = false then .error .needsSnapshot
          else match o.attrValue with
            | none => .error .pyFailure
            | some _ =>
                match o.guardPush with
                | .error e => .error e
                | .ok () => o.writeValue := rfl

theorem encodeDataclassAt_source_denotation (o : DataclassAtObs) :
    encodeDataclassAtSource o =
      match o.dictAttr with
      | some _ =>
          if o.dictAttrIsDict then o.dictMembersOutcome
          else .error (.unsupportedType o.offenderName)
      | none =>
          if o.attrErrorMatches = false then .error .pyFailure
          else if o.tempCreated = false then .error .pyFailure
          else dataclassTempLoop o o.fieldsNext := rfl

/-! ## Branch theorems -/

theorem encodeAdapter_source_refill_failure (o : EncodeAdapterObs)
    (e : SourceError) (hroom : o.room < scalarRoom)
    (hrefill : o.refill = .error e) :
    encodeAdapterSource o = .error e := by
  simp [encodeAdapterSource, hroom, hrefill]

theorem encodeAdapter_source_room_sufficient (o : EncodeAdapterObs)
    (hroom : scalarRoom ≤ o.room) :
    encodeAdapterSource o = o.body := by
  simp [encodeAdapterSource, Nat.not_lt.mpr hroom]

theorem encodeAdapterAt_source_adapterKind_error (o : AdapterAtObs)
    (e : SourceError) (hkind : o.adapterKind = .error e) :
    encodeAdapterAtSource o = .error e := by
  simp [encodeAdapterAtSource, hkind]

theorem encodeAdapterAt_source_date (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .date) :
    encodeAdapterAtSource o = o.dateOutcome := by
  simp [encodeAdapterAtSource, hkind]

theorem encodeAdapterAt_source_datetime_no_tz (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .datetime)
    (hgate : o.dateTimeTz = false ∨ o.pythonCapable = true) :
    encodeAdapterAtSource o = o.datetimeOutcome := by
  rcases hgate with h | h
  · simp [encodeAdapterAtSource, hkind, h]
  · simp [encodeAdapterAtSource, hkind, h]

theorem encodeAdapterAt_source_datetime_needs_snapshot (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .datetime)
    (htz : o.dateTimeTz = true) (hcap : o.pythonCapable = false) :
    encodeAdapterAtSource o = .error .needsSnapshot := by
  simp [encodeAdapterAtSource, hkind, htz, hcap]

theorem encodeAdapterAt_source_time (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .time) :
    encodeAdapterAtSource o = o.timeOutcome := by
  simp [encodeAdapterAtSource, hkind]

theorem encodeAdapterAt_source_uuid (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .uuid) :
    encodeAdapterAtSource o = o.uuidOutcome := by
  simp [encodeAdapterAtSource, hkind]

theorem encodeAdapterAt_source_enum (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .enumMember) :
    encodeAdapterAtSource o = o.enumOutcome := by
  simp [encodeAdapterAtSource, hkind]

theorem encodeAdapterAt_source_dataclass_needs_snapshot (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .dataclass)
    (hcap : o.pythonCapable = false) :
    encodeAdapterAtSource o = .error .needsSnapshot := by
  simp [encodeAdapterAtSource, hkind, hcap]

theorem encodeAdapterAt_source_dataclass_missing_fields (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .dataclass)
    (hcap : o.pythonCapable = true) (hfields : o.dataclassFieldsPresent = false) :
    encodeAdapterAtSource o = .error .pyFailure := by
  simp [encodeAdapterAtSource, hkind, hcap, hfields]

theorem encodeAdapterAt_source_dataclass_ok (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .dataclass)
    (hcap : o.pythonCapable = true) (hfields : o.dataclassFieldsPresent = true) :
    encodeAdapterAtSource o = o.dataclassOutcome := by
  simp [encodeAdapterAtSource, hkind, hcap, hfields]

theorem encodeAdapterAt_source_other_no_default_refused (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .other) (hdef : o.defaultPresent = false) :
    encodeAdapterAtSource o = .error (.unsupportedType o.offenderName) := by
  simp [encodeAdapterAtSource, hkind, hdef]

theorem encodeAdapterAt_source_other_needs_snapshot (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .other) (hdef : o.defaultPresent = true)
    (hcap : o.pythonCapable = false) :
    encodeAdapterAtSource o = .error .needsSnapshot := by
  simp [encodeAdapterAtSource, hkind, hdef, hcap]

theorem encodeAdapterAt_source_other_default_recursion_limit (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .other) (hdef : o.defaultPresent = true)
    (hcap : o.pythonCapable = true) (hdepth : 255 ≤ o.defaultDepth) :
    encodeAdapterAtSource o = .error .defaultRecursionLimit := by
  simp [encodeAdapterAtSource, hkind, hdef, hcap, hdepth]

theorem encodeAdapterAt_source_other_default_call_raised_refused (o : AdapterAtObs)
    (hkind : o.adapterKind = .ok .other) (hdef : o.defaultPresent = true)
    (hcap : o.pythonCapable = true) (hdepth : ¬ 255 ≤ o.defaultDepth)
    (hcall : o.defaultCallResult = none) :
    encodeAdapterAtSource o = .error (.unsupportedType o.offenderName) := by
  simp [encodeAdapterAtSource, hkind, hdef, hcap, hdepth, hcall]

theorem encodeAdapterAt_source_other_default_result (o : AdapterAtObs)
    (r : Nat) (hkind : o.adapterKind = .ok .other) (hdef : o.defaultPresent = true)
    (hcap : o.pythonCapable = true) (hdepth : ¬ 255 ≤ o.defaultDepth)
    (hcall : o.defaultCallResult = some r) :
    encodeAdapterAtSource o = o.defaultResultOutcome := by
  simp [encodeAdapterAtSource, hkind, hdef, hcap, hdepth, hcall]

theorem encodeUuidAt_source_fast (o : UuidAtObs) (v : Nat)
    (hfast : o.uuidFast = some v) :
    encodeUuidAtSource o = o.fastWrite v := by
  simp [encodeUuidAtSource, hfast]

theorem encodeUuidAt_source_needs_snapshot (o : UuidAtObs)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = false) :
    encodeUuidAtSource o = .error .needsSnapshot := by
  simp [encodeUuidAtSource, hfast, hcap]

theorem encodeUuidAt_source_attr_error (o : UuidAtObs) (e : SourceError)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = true)
    (hattr : o.uuidAttr = .error e) :
    encodeUuidAtSource o = .error e := by
  simp [encodeUuidAtSource, hfast, hcap, hattr]

theorem encodeUuidAt_source_attr_some (o : UuidAtObs) (v : Nat)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = true)
    (hattr : o.uuidAttr = .ok (some v)) :
    encodeUuidAtSource o = o.attrWrite v := by
  simp [encodeUuidAtSource, hfast, hcap, hattr]

theorem encodeUuidAt_source_str_failure (o : UuidAtObs)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = true)
    (hattr : o.uuidAttr = .ok none)
    (hfail : o.strResult = none ∨ o.utf8Result = none ∨
      ∃ p len, o.utf8Result = some (p, len) ∧ len < 0) :
    encodeUuidAtSource o = .error .pyFailure := by
  rcases hfail with h | h | ⟨p, len, h, hneg⟩
  · simp [encodeUuidAtSource, hfast, hcap, hattr, h]
  · cases hs : o.strResult <;> simp [encodeUuidAtSource, hfast, hcap, hattr, hs, h]
  · cases hs : o.strResult <;>
      simp [encodeUuidAtSource, hfast, hcap, hattr, hs, h, hneg]

theorem encodeUuidAt_source_str_ok (o : UuidAtObs) (s p : Nat) (len : Int)
    (hfast : o.uuidFast = none) (hcap : o.pythonCapable = true)
    (hattr : o.uuidAttr = .ok none) (hstr : o.strResult = some s)
    (hutf8 : o.utf8Result = some (p, len)) (hlen : ¬ len < 0) :
    encodeUuidAtSource o = o.putString len.toNat := by
  simp [encodeUuidAtSource, hfast, hcap, hattr, hstr, hutf8, hlen]

theorem encodeEnumAt_source_fast_error (o : EnumAtObs) (e : SourceError)
    (hfast : o.enumFast = true) (hval : o.fastValue = .error e) :
    encodeEnumAtSource o = .error e := by
  simp [encodeEnumAtSource, hfast, hval]

theorem encodeEnumAt_source_fast_some_no_snapshot (o : EnumAtObs) (v : Nat)
    (hfast : o.enumFast = true) (hval : o.fastValue = .ok (some v))
    (hguard : o.guardPush = .ok ()) :
    encodeEnumAtSource o = o.writeValue := by
  simp [encodeEnumAtSource, hfast, hval, hguard]

theorem encodeEnumAt_source_needs_snapshot (o : EnumAtObs)
    (hinit : o.enumFast = false ∨ o.fastValue = .ok none)
    (hcap : o.pythonCapable = false) :
    encodeEnumAtSource o = .error .needsSnapshot := by
  cases hf : o.enumFast with
  | true =>
      rcases hinit with h | h
      · simp [hf] at h
      · simp [encodeEnumAtSource, hf, h, hcap]
  | false =>
      rcases hinit with h | h
      · simp [encodeEnumAtSource, hf, hcap]
      · simp [encodeEnumAtSource, hf, hcap]

theorem encodeEnumAt_source_attr_missing (o : EnumAtObs)
    (hinit : o.enumFast = false ∨ o.fastValue = .ok none)
    (hcap : o.pythonCapable = true) (hattr : o.attrValue = none) :
    encodeEnumAtSource o = .error .pyFailure := by
  cases hf : o.enumFast with
  | true =>
      rcases hinit with h | h
      · simp [hf] at h
      · simp [encodeEnumAtSource, hf, h, hcap, hattr]
  | false =>
      simp [encodeEnumAtSource, hf, hcap, hattr]

theorem encodeEnumAt_source_guard_error (o : EnumAtObs) (v : Nat)
    (e : SourceError)
    (hval :
      (if o.enumFast then o.fastValue else .ok none) = .ok (some v) ∨
      ((if o.enumFast then o.fastValue else .ok none) = .ok none ∧
        o.pythonCapable = true ∧ o.attrValue = some v))
    (hguard : o.guardPush = .error e) :
    encodeEnumAtSource o = .error e := by
  unfold encodeEnumAtSource
  rcases hval with h | ⟨h, hcap, hattr⟩
  · simp [h, hguard]
  · simp [h, hcap, hattr, hguard]

theorem encodeEnumAt_source_write (o : EnumAtObs) (v : Nat)
    (hval :
      (if o.enumFast then o.fastValue else .ok none) = .ok (some v) ∨
      ((if o.enumFast then o.fastValue else .ok none) = .ok none ∧
        o.pythonCapable = true ∧ o.attrValue = some v))
    (hguard : o.guardPush = .ok ()) :
    encodeEnumAtSource o = o.writeValue := by
  unfold encodeEnumAtSource
  rcases hval with h | ⟨h, hcap, hattr⟩
  · simp [h, hguard]
  · simp [h, hcap, hattr, hguard]

theorem dataclassTempLoop_nil (o : DataclassAtObs) :
    dataclassTempLoop o [] = o.tempMembersOutcome := rfl

theorem dataclassTempLoop_null_name (o : DataclassAtObs)
    (rest : List (Option Nat)) :
    dataclassTempLoop o (none :: rest) = .error .pyFailure := rfl

theorem dataclassTempLoop_missing_attr_continue (o : DataclassAtObs)
    (field : Nat) (rest : List (Option Nat))
    (h : o.fieldAttr field = .missingAttribute) :
    dataclassTempLoop o (some field :: rest) = dataclassTempLoop o rest := by
  simp [dataclassTempLoop, h]

theorem dataclassTempLoop_attr_failure (o : DataclassAtObs)
    (field : Nat) (rest : List (Option Nat))
    (h : o.fieldAttr field = .failure) :
    dataclassTempLoop o (some field :: rest) = .error .pyFailure := by
  simp [dataclassTempLoop, h]

theorem dataclassTempLoop_set_failure (o : DataclassAtObs)
    (field obj : Nat) (rest : List (Option Nat))
    (hattr : o.fieldAttr field = .present obj)
    (hset : o.setItemOk field = false) :
    dataclassTempLoop o (some field :: rest) = .error .pyFailure := by
  simp [dataclassTempLoop, hattr, hset]

theorem dataclassTempLoop_ok (o : DataclassAtObs)
    (field obj : Nat) (rest : List (Option Nat))
    (hattr : o.fieldAttr field = .present obj)
    (hset : o.setItemOk field = true) :
    dataclassTempLoop o (some field :: rest) = dataclassTempLoop o rest := by
  simp [dataclassTempLoop, hattr, hset]

theorem encodeDataclassAt_source_dict_members (o : DataclassAtObs)
    (d : Nat) (h : o.dictAttr = some d) (hisdict : o.dictAttrIsDict = true) :
    encodeDataclassAtSource o = o.dictMembersOutcome := by
  simp [encodeDataclassAtSource, h, hisdict]

theorem encodeDataclassAt_source_dict_wrong_type (o : DataclassAtObs)
    (d : Nat) (h : o.dictAttr = some d) (hisdict : o.dictAttrIsDict = false) :
    encodeDataclassAtSource o = .error (.unsupportedType o.offenderName) := by
  simp [encodeDataclassAtSource, h, hisdict]

theorem encodeDataclassAt_source_absent_attr_error_failure (o : DataclassAtObs)
    (h : o.dictAttr = none) (hmatch : o.attrErrorMatches = false) :
    encodeDataclassAtSource o = .error .pyFailure := by
  simp [encodeDataclassAtSource, h, hmatch]

theorem encodeDataclassAt_source_temp_alloc_failure (o : DataclassAtObs)
    (h : o.dictAttr = none) (hmatch : o.attrErrorMatches = true)
    (htemp : o.tempCreated = false) :
    encodeDataclassAtSource o = .error .pyFailure := by
  simp [encodeDataclassAtSource, h, hmatch, htemp]

theorem encodeDataclassAt_source_temp_loop (o : DataclassAtObs)
    (h : o.dictAttr = none) (hmatch : o.attrErrorMatches = true)
    (htemp : o.tempCreated = true) :
    encodeDataclassAtSource o = dataclassTempLoop o o.fieldsNext := by
  simp [encodeDataclassAtSource, h, hmatch, htemp]

theorem encodeAdapterAt_source_refines_dispatchKind
    (o : AdapterAtObs) (cfg : DumpsConfig) (k : AdapterKind) (name : String)
    (hkind : o.adapterKind = .ok k)
    (hdefault : o.defaultPresent = cfg.defaultPresent) :
    (k ≠ .other → dispatchKind cfg k name = .adapter) ∧
    (k = .other → cfg.defaultPresent = true → dispatchKind cfg k name = .callDefault) ∧
    (k = .other → cfg.defaultPresent = false →
      dispatchKind cfg k name = .refuse (.unsupportedType name)) := by
  constructor
  · intro hk
    cases k with
    | other => exact absurd rfl hk
    | date | datetime | time | uuid | enumMember | dataclass => rfl
  constructor
  · intro hk hd
    subst hk
    simp [dispatchKind, hd]
  · intro hk hd
    subst hk
    simp [dispatchKind, hd]

theorem adapterAtNeedsSnapshot_imp_not_capable (o : AdapterAtObs)
    (hcont : o.NoNeedsSnapshotContinuation)
    (hns : encodeAdapterAtSource o = .error .needsSnapshot) :
    o.pythonCapable = false := by
  dsimp only [AdapterAtObs.NoNeedsSnapshotContinuation] at hcont
  rcases hcont with ⟨hadapter, hdate, hdatetime, htime, huuid, henum, hdataclass, hdefault⟩
  cases hk : o.adapterKind with
  | error e =>
      simp [encodeAdapterAtSource, hk] at hns
      exact False.elim ((hadapter e hk) hns)
  | ok k =>
      cases k with
      | date =>
          simp [encodeAdapterAtSource, hk] at hns
          exact False.elim ((hdate .needsSnapshot hns) rfl)
      | time =>
          simp [encodeAdapterAtSource, hk] at hns
          exact False.elim ((htime .needsSnapshot hns) rfl)
      | uuid =>
          simp [encodeAdapterAtSource, hk] at hns
          exact False.elim ((huuid .needsSnapshot hns) rfl)
      | enumMember =>
          simp [encodeAdapterAtSource, hk] at hns
          exact False.elim ((henum .needsSnapshot hns) rfl)
      | datetime =>
          by_cases hgate : o.dateTimeTz = true ∧ o.pythonCapable = false
          · exact hgate.2
          · simp [encodeAdapterAtSource, hk, hgate] at hns
            exact False.elim ((hdatetime .needsSnapshot hns) rfl)
      | dataclass =>
          by_cases hcap : o.pythonCapable = false
          · exact hcap
          · have hcap' : o.pythonCapable = true := by
              cases h : o.pythonCapable <;> simp_all
            by_cases hfields : o.dataclassFieldsPresent = false
            · simp [encodeAdapterAtSource, hk, hcap', hfields] at hns
            · simp [encodeAdapterAtSource, hk, hcap', hfields] at hns
              exact False.elim ((hdataclass .needsSnapshot hns) rfl)
      | other =>
          by_cases hdef : o.defaultPresent = false
          · simp [encodeAdapterAtSource, hk, hdef] at hns
          · by_cases hcap : o.pythonCapable = false
            · exact hcap
            · have hdef' : o.defaultPresent = true := by
                cases h : o.defaultPresent <;> simp_all
              have hcap' : o.pythonCapable = true := by
                cases h : o.pythonCapable <;> simp_all
              by_cases hdepth : 255 ≤ o.defaultDepth
              · simp [encodeAdapterAtSource, hk, hdef', hcap', hdepth] at hns
              · cases hcall : o.defaultCallResult with
                | none =>
                    simp [encodeAdapterAtSource, hk, hdef', hcap', hdepth, hcall] at hns
                | some r =>
                    simp [encodeAdapterAtSource, hk, hdef', hcap', hdepth, hcall] at hns
                    exact False.elim ((hdefault .needsSnapshot hns) rfl)

theorem dispatch_eq_dispatchKind_of_adapter
    (g : AdapterGraph) (cfg : DumpsConfig) (o : ObjId)
    (a : AdapterObj) (k : AdapterKind) (name : String)
    (hnative : (g.py.heap.lookup o).isSome = false)
    (hadapter : g.adapter? o = some a)
    (hnotNumpy : a ≠ .numpy)
    (hkind : adapterKindOf a = some k)
    (hother : k = .other → a = .unsupported name) :
    dispatch g cfg o = dispatchKind cfg k name := by
  cases a with
  | numpy => exact absurd rfl hnotNumpy
  | unsupported n =>
      have hk : k = .other := by
        have := hkind
        simp [adapterKindOf] at this
        exact this.symm
      have hn : n = name := by
        have h := hother hk
        simp at h
        exact h
      subst hn
      subst hk
      cases cfg.defaultPresent <;>
        simp [dispatch, dispatchKind, hnative, hadapter]
  | date y m d =>
      cases k <;>
        simp_all [adapterKindOf, dispatch, dispatchKind, hnative, hadapter]
  | datetime y mo d h mi s micro off =>
      cases k <;>
        simp_all [adapterKindOf, dispatch, dispatchKind, hnative, hadapter]
  | time h mi s micro tz =>
      cases k <;>
        simp_all [adapterKindOf, dispatch, dispatchKind, hnative, hadapter]
  | uuid bits =>
      cases k <;>
        simp_all [adapterKindOf, dispatch, dispatchKind, hnative, hadapter]
  | enum v =>
      cases k <;>
        simp_all [adapterKindOf, dispatch, dispatchKind, hnative, hadapter]
  | dataclass fs =>
      cases k <;>
        simp_all [adapterKindOf, dispatch, dispatchKind, hnative, hadapter]

/-! ## Non-vacuity witnesses -/

theorem witness_encodeAdapter_source :
    encodeAdapterSource
        { room := 0, refill := .error .pyFailure, body := .ok () } =
      .error .pyFailure ∧
    encodeAdapterSource
        { room := 64, refill := .error .pyFailure, body := .ok () } =
      .ok () := by
  simp [encodeAdapterSource, scalarRoom]

theorem witness_encodeAdapterAt_branches :
    let base : AdapterAtObs :=
      { adapterKind := .ok .date, dateTimeTz := false, pythonCapable := true,
        offenderName := "Thing", dateOutcome := .ok (), datetimeOutcome := .ok (),
        timeOutcome := .ok (), uuidOutcome := .ok (), enumOutcome := .ok (),
        dataclassFieldsPresent := true, dataclassOutcome := .ok (),
        defaultPresent := false, defaultDepth := 0, defaultCallResult := none,
        defaultResultOutcome := .ok () }
    encodeAdapterAtSource base = .ok () ∧
    encodeAdapterAtSource { base with adapterKind := .ok .datetime, dateTimeTz := true, pythonCapable := false } = .error .needsSnapshot ∧
    encodeAdapterAtSource { base with adapterKind := .ok .dataclass, pythonCapable := false } = .error .needsSnapshot ∧
    encodeAdapterAtSource { base with adapterKind := .ok .dataclass, pythonCapable := true, dataclassFieldsPresent := false } = .error .pyFailure ∧
    encodeAdapterAtSource { base with adapterKind := .ok .other, defaultPresent := false, pythonCapable := false } = .error (.unsupportedType "Thing") ∧
    encodeAdapterAtSource { base with adapterKind := .ok .other, defaultPresent := true, pythonCapable := false } = .error .needsSnapshot ∧
    encodeAdapterAtSource { base with adapterKind := .ok .other, defaultPresent := true, pythonCapable := true, defaultDepth := 255 } = .error .defaultRecursionLimit ∧
    encodeAdapterAtSource { base with adapterKind := .ok .other, defaultPresent := true, pythonCapable := true, defaultCallResult := none } = .error (.unsupportedType "Thing") ∧
    encodeAdapterAtSource { base with adapterKind := .ok .other, defaultPresent := true, pythonCapable := true, defaultCallResult := some 3, defaultResultOutcome := .ok () } = .ok () := by
  simp [encodeAdapterAtSource]

theorem witness_encodeUuidAt_branches :
    let base : UuidAtObs :=
      { uuidFast := none, fastWrite := fun _ => .ok (), pythonCapable := false,
        uuidAttr := .ok none, attrWrite := fun _ => .ok (), strResult := none,
        utf8Result := none, putString := fun _ => .ok () }
    encodeUuidAtSource { base with uuidFast := some 7 } = .ok () ∧
    encodeUuidAtSource base = .error .needsSnapshot ∧
    encodeUuidAtSource { base with pythonCapable := true, uuidAttr := .error .pyFailure } = .error .pyFailure ∧
    encodeUuidAtSource { base with pythonCapable := true, uuidAttr := .ok (some 7) } = .ok () ∧
    encodeUuidAtSource { base with pythonCapable := true } = .error .pyFailure ∧
    encodeUuidAtSource { base with pythonCapable := true, strResult := some 1, utf8Result := none } = .error .pyFailure ∧
    encodeUuidAtSource { base with pythonCapable := true, strResult := some 1, utf8Result := some (0, -1) } = .error .pyFailure ∧
    encodeUuidAtSource { base with pythonCapable := true, strResult := some 1, utf8Result := some (0, 3) } = .ok () := by
  simp [encodeUuidAtSource]

theorem witness_encodeEnumAt_branches :
    let base : EnumAtObs :=
      { enumFast := false, fastValue := .ok none, pythonCapable := false,
        attrValue := none, guardPush := .ok (), writeValue := .ok () }
    encodeEnumAtSource { base with enumFast := true, fastValue := .error .pyFailure } = .error .pyFailure ∧
    encodeEnumAtSource { base with enumFast := true, fastValue := .ok (some 1) } = .ok () ∧
    encodeEnumAtSource base = .error .needsSnapshot ∧
    encodeEnumAtSource { base with pythonCapable := true } = .error .pyFailure ∧
    encodeEnumAtSource { base with pythonCapable := true, attrValue := some 1, guardPush := .error .depthExceeded } = .error .depthExceeded ∧
    encodeEnumAtSource { base with pythonCapable := true, attrValue := some 1 } = .ok () := by
  simp [encodeEnumAtSource]

theorem witness_encodeDataclassAt_branches :
    let base : DataclassAtObs :=
      { offenderName := "Thing", dictAttr := some 1, dictAttrIsDict := true,
        attrErrorMatches := true, tempCreated := true, fieldsNext := [],
        fieldAttr := fun _ => .missingAttribute, setItemOk := fun _ => true,
        dictMembersOutcome := .ok (), tempMembersOutcome := .ok () }
    encodeDataclassAtSource base = .ok () ∧
    encodeDataclassAtSource { base with dictAttrIsDict := false } = .error (.unsupportedType "Thing") ∧
    encodeDataclassAtSource { base with dictAttr := none, attrErrorMatches := false } = .error .pyFailure ∧
    encodeDataclassAtSource { base with dictAttr := none, tempCreated := false } = .error .pyFailure ∧
    encodeDataclassAtSource { base with dictAttr := none, fieldsNext := [none] } = .error .pyFailure ∧
    encodeDataclassAtSource { base with dictAttr := none, fieldsNext := [some 1], fieldAttr := fun _ => .failure } = .error .pyFailure ∧
    encodeDataclassAtSource { base with dictAttr := none, fieldsNext := [some 1], fieldAttr := fun _ => .present 3, setItemOk := fun _ => false } = .error .pyFailure ∧
    encodeDataclassAtSource { base with dictAttr := none, fieldsNext := [some 1], fieldAttr := fun _ => .present 3 } = .ok () := by
  simp [encodeDataclassAtSource, dataclassTempLoop]

theorem witness_encodeAdapterAt_dispatchKind :
    let cfg : DumpsConfig :=
      { options := Zjson.Python.Dumps.Options.ofBits 0, defaultPresent := true }
    dispatchKind cfg .date "x" = .adapter ∧
    dispatchKind cfg .other "x" = .callDefault ∧
    dispatchKind { cfg with defaultPresent := false } .other "x" =
      .refuse (.unsupportedType "x") := by
  simp [dispatchKind]

theorem witness_adapterNoNeedsSnapshotContinuation :
    let obs : AdapterAtObs :=
      { adapterKind := .ok .datetime, dateTimeTz := true, pythonCapable := false,
        offenderName := "Thing", dateOutcome := .ok (), datetimeOutcome := .ok (),
        timeOutcome := .ok (), uuidOutcome := .ok (), enumOutcome := .ok (),
        dataclassFieldsPresent := true, dataclassOutcome := .ok (),
        defaultPresent := false, defaultDepth := 0, defaultCallResult := none,
        defaultResultOutcome := .ok () }
    obs.NoNeedsSnapshotContinuation ∧
    encodeAdapterAtSource obs = .error .needsSnapshot ∧
    obs.pythonCapable = false ∧
    encodeAdapterAtSource { obs with pythonCapable := true } = .ok () := by
  simp [AdapterAtObs.NoNeedsSnapshotContinuation, NoNeedsSnapshotContinuation,
    encodeAdapterAtSource]

#print axioms adapterTraversalSource_pin_shape
#print axioms dateTimeHasTz_source_denotation
#print axioms encodeAdapter_source_denotation
#print axioms encodeAdapterAt_source_denotation
#print axioms encodeUuidAt_source_denotation
#print axioms encodeEnumAt_source_denotation
#print axioms encodeDataclassAt_source_denotation
#print axioms encodeAdapter_source_refill_failure
#print axioms encodeAdapter_source_room_sufficient
#print axioms encodeAdapterAt_source_adapterKind_error
#print axioms encodeAdapterAt_source_date
#print axioms encodeAdapterAt_source_datetime_no_tz
#print axioms encodeAdapterAt_source_datetime_needs_snapshot
#print axioms encodeAdapterAt_source_time
#print axioms encodeAdapterAt_source_uuid
#print axioms encodeAdapterAt_source_enum
#print axioms encodeAdapterAt_source_dataclass_needs_snapshot
#print axioms encodeAdapterAt_source_dataclass_missing_fields
#print axioms encodeAdapterAt_source_dataclass_ok
#print axioms encodeAdapterAt_source_other_no_default_refused
#print axioms encodeAdapterAt_source_other_needs_snapshot
#print axioms encodeAdapterAt_source_other_default_recursion_limit
#print axioms encodeAdapterAt_source_other_default_call_raised_refused
#print axioms encodeAdapterAt_source_other_default_result
#print axioms encodeUuidAt_source_fast
#print axioms encodeUuidAt_source_needs_snapshot
#print axioms encodeUuidAt_source_attr_error
#print axioms encodeUuidAt_source_attr_some
#print axioms encodeUuidAt_source_str_failure
#print axioms encodeUuidAt_source_str_ok
#print axioms encodeEnumAt_source_fast_error
#print axioms encodeEnumAt_source_fast_some_no_snapshot
#print axioms encodeEnumAt_source_needs_snapshot
#print axioms encodeEnumAt_source_attr_missing
#print axioms encodeEnumAt_source_guard_error
#print axioms encodeEnumAt_source_write
#print axioms dataclassTempLoop_nil
#print axioms dataclassTempLoop_null_name
#print axioms dataclassTempLoop_missing_attr_continue
#print axioms dataclassTempLoop_attr_failure
#print axioms dataclassTempLoop_set_failure
#print axioms dataclassTempLoop_ok
#print axioms encodeDataclassAt_source_dict_members
#print axioms encodeDataclassAt_source_dict_wrong_type
#print axioms encodeDataclassAt_source_absent_attr_error_failure
#print axioms encodeDataclassAt_source_temp_alloc_failure
#print axioms encodeDataclassAt_source_temp_loop
#print axioms encodeAdapterAt_source_refines_dispatchKind
#print axioms adapterAtNeedsSnapshot_imp_not_capable
#print axioms dispatch_eq_dispatchKind_of_adapter
#print axioms witness_encodeAdapter_source
#print axioms witness_encodeAdapterAt_branches
#print axioms witness_encodeUuidAt_branches
#print axioms witness_encodeEnumAt_branches
#print axioms witness_encodeDataclassAt_branches
#print axioms witness_encodeAdapterAt_dispatchKind
#print axioms witness_adapterNoNeedsSnapshotContinuation

end Zjson.CPython
