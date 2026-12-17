/-
Source-level denotation for the shipped object-key dispatch `keyBody` in
`python/src/zigolean_json_ext.zig` (`3491-3528`).

The slice is pinned by exact text and SHA-256 digest.  The model follows the
source branch order: an exact string key is read through `unicodeSpan` before
the non-string-key option is consulted; a non-string key is refused unless
`non_str_keys` is set; bool, None, long and float keys then produce their
text; the adapter kind comes from `try adapterKind(ctx, key)`, and the switch
dispatches `.date`, `.datetime` (with the `dateTimeHasTz(key) and
!ctx.python_capable` snapshot gate), `.time`, `.uuid`, `.enum_member` (direct
`enumKeyBody` result with its possible owned flag), `.dataclass` and `.other`.
The CPython attribute and subtype call semantics remain the external X4
boundary; `Encoder.Checks` verifies the source pin anchor and digest shape.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

open Zjson.Theory.ZigSubset.Encoder

/-- Exact text of `keyBody`
(`python/src/zigolean_json_ext.zig:4258-4297`),
sha256 `698f4c63ab444901f2d2106893929942365654c1c2b2bf7c016da76356c19f79`. -/
def keyBodySourceText : String :=
  "fn keyBody(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    key: *PyObject,\n" ++
  "    scratch: *[json_encode.key_text_cap]u8,\n" ++
  ") EncodeFailure!KeyBody {\n" ++
  "    const t = key.ob_type;\n" ++
  "    if (typeIs(t, @ptrCast(&PyUnicode_Type))) {\n" ++
  "        return .{ .text = unicodeSpan(key) orelse return error.PyFailure };\n" ++
  "    }\n" ++
  "    if (!ctx.enc.opts.non_str_keys) {\n" ++
  "        setOffender(ctx, key);\n" ++
  "        return error.NonStringKey;\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyBool_Type))) {\n" ++
  "        return .{ .text = if (key == &_Py_TrueStruct) \"true\" else \"false\" };\n" ++
  "    }\n" ++
  "    if (key == &_Py_NoneStruct) return .{ .text = \"null\" };\n" ++
  "    if (typeIs(t, @ptrCast(&PyLong_Type))) return .{ .text = try intKeyText(key, scratch) };\n" ++
  "    if (typeIs(t, @ptrCast(&PyFloat_Type))) {\n" ++
  "        const head: *const PyFloatPrefix = @ptrCast(key);\n" ++
  "        return .{ .text = try json_encode.keyFloatText(scratch, head.ob_fval) };\n" ++
  "    }\n" ++
  "    const kind = try adapterKind(ctx, key);\n" ++
  "    switch (kind) {\n" ++
  "        .date => return .{ .text = try temporalKeyBody(scratch, key, .date) },\n" ++
  "        .datetime => {\n" ++
  "            const aware = dateTimeHasTz(key);\n" ++
  "            if (aware and !ctx.python_capable) return error.NeedsSnapshot;\n" ++
  "            if (aware) notePython(ctx);\n" ++
  "            return .{ .text = try temporalKeyBody(scratch, key, .datetime) };\n" ++
  "        },\n" ++
  "        .time => return .{ .text = try temporalKeyBody(scratch, key, .time) },\n" ++
  "        .uuid => return .{ .text = try uuidKeyBody(ctx, scratch, key) },\n" ++
  "        .enum_member => return enumKeyBody(ctx, key, scratch),\n" ++
  "        .dataclass, .other => {\n" ++
  "            setOffender(ctx, key);\n" ++
  "            return error.NonStringKeyType;\n" ++
  "        },\n" ++
  "    }\n" ++
  "}\n"

def keyBodySha256 : String :=
  "698f4c63ab444901f2d2106893929942365654c1c2b2bf7c016da76356c19f79"

theorem keyBodySource_pin_shape : keyBodySha256.length = 64 := by decide

/-- The adapter kinds `adapterKind` can return, matching the source enum
constants. -/
inductive KeyAdapterKind
  | other | date | datetime | time | uuid | enumMember | dataclass
deriving Repr, DecidableEq

/-- The returned key body: its text and whether the text owns a Python
reference (the enum-key route may hand one back). -/
structure KeyBodyResult where
  text : String
  owned : Bool := false
deriving Repr, DecidableEq

/-- The observed type flags, adapter-kind result and call outcomes `keyBody`
branches on. -/
structure KeyBodyObs where
  unicodeType : Bool
  nonStrKeys : Bool
  nonStringKeyName : String
  boolType : Bool
  trueAddrMatch : Bool
  noneAddrMatch : Bool
  longType : Bool
  floatType : Bool
  pythonCapable : Bool
  adapterKind : Except SourceError KeyAdapterKind
  datetimeTz : Bool
  unicodeSpan : Option String
  intKey : Except SourceError String
  floatKey : Except SourceError String
  dateKey : Except SourceError String
  datetimeKey : Except SourceError String
  timeKey : Except SourceError String
  uuidKey : Except SourceError String
  enumKey : Except SourceError KeyBodyResult
deriving Repr

def textResult (r : Except SourceError String) : Except SourceError KeyBodyResult :=
  match r with
  | .ok s => .ok { text := s, owned := false }
  | .error e => .error e

/-- Source `keyBody` dispatch in source order. -/
def keyBodySource (o : KeyBodyObs) : Except SourceError KeyBodyResult :=
  if o.unicodeType then
    match o.unicodeSpan with
    | some s => .ok { text := s, owned := false }
    | none => .error .pyFailure
  else if o.nonStrKeys = false then
    .error (.nonStringKey o.nonStringKeyName)
  else if o.boolType then
    .ok { text := (if o.trueAddrMatch then "true" else "false"), owned := false }
  else if o.noneAddrMatch then
    .ok { text := "null", owned := false }
  else if o.longType then
    textResult o.intKey
  else if o.floatType then
    textResult o.floatKey
  else match o.adapterKind with
    | .error e => .error e
    | .ok .date => textResult o.dateKey
    | .ok .datetime =>
        if o.datetimeTz = true ∧ o.pythonCapable = false then
          .error .needsSnapshot
        else
          textResult o.datetimeKey
    | .ok .time => textResult o.timeKey
    | .ok .uuid => textResult o.uuidKey
    | .ok .enumMember => o.enumKey
    | .ok .dataclass => .error .nonStringKeyType
    | .ok .other => .error .nonStringKeyType

/-- An exact string key is handled first, before the `non_str_keys` gate, and
its missing span is `error.PyFailure`. -/
theorem keyBodySource_string (o : KeyBodyObs) (huni : o.unicodeType = true) :
    keyBodySource o =
      match o.unicodeSpan with
      | some s => .ok { text := s, owned := false }
      | none => .error .pyFailure := by
  unfold keyBodySource
  simp [huni]

/-- Without `OPT_NON_STR_KEYS`, every non-string key is the `NonStringKey`
refusal before any other type test or adapter call. -/
theorem keyBodySource_non_str_refused (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = false) :
    keyBodySource o = .error (.nonStringKey o.nonStringKeyName) := by
  unfold keyBodySource
  simp [huni, hnon]

/-- With the flag set, bool and None keys produce their fixed spellings. -/
theorem keyBodySource_bool (o : KeyBodyObs) (huni : o.unicodeType = false)
    (hnon : o.nonStrKeys = true) (hbool : o.boolType = true) :
    keyBodySource o =
      .ok { text := (if o.trueAddrMatch then "true" else "false"), owned := false } := by
  unfold keyBodySource
  simp [huni, hnon, hbool]

theorem keyBodySource_none (o : KeyBodyObs) (huni : o.unicodeType = false)
    (hnon : o.nonStrKeys = true) (hbool : o.boolType = false)
    (hnone : o.noneAddrMatch = true) :
    keyBodySource o = .ok { text := "null", owned := false } := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone]

/-- Long and float keys delegate to their text helpers in source order. -/
theorem keyBodySource_long (o : KeyBodyObs) (huni : o.unicodeType = false)
    (hnon : o.nonStrKeys = true) (hbool : o.boolType = false)
    (hnone : o.noneAddrMatch = false) (hlong : o.longType = true) :
    keyBodySource o = textResult o.intKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong]

theorem keyBodySource_float (o : KeyBodyObs) (huni : o.unicodeType = false)
    (hnon : o.nonStrKeys = true) (hbool : o.boolType = false)
    (hnone : o.noneAddrMatch = false) (hlong : o.longType = false)
    (hfloat : o.floatType = true) :
    keyBodySource o = textResult o.floatKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat]

/-- A failing `adapterKind` call propagates its source error. -/
theorem keyBodySource_adapter_error (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (e : SourceError) (hadapter : o.adapterKind = .error e) :
    keyBodySource o = .error e := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hadapter]

theorem keyBodySource_date (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hadapter : o.adapterKind = .ok .date) :
    keyBodySource o = textResult o.dateKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hadapter]

theorem keyBodySource_datetime_no_tz (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hadapter : o.adapterKind = .ok .datetime)
    (hgate : o.datetimeTz = false ∨ o.pythonCapable = true) :
    keyBodySource o = textResult o.datetimeKey := by
  rcases hgate with h | h
  · unfold keyBodySource
    simp [huni, hnon, hbool, hnone, hlong, hfloat, hadapter, h]
  · unfold keyBodySource
    simp [huni, hnon, hbool, hnone, hlong, hfloat, hadapter, h]

theorem keyBodySource_datetime_needs_snapshot (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hadapter : o.adapterKind = .ok .datetime)
    (htz : o.datetimeTz = true) (hcap : o.pythonCapable = false) :
    keyBodySource o = .error .needsSnapshot := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hadapter, htz, hcap]

theorem keyBodySource_time (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hadapter : o.adapterKind = .ok .time) :
    keyBodySource o = textResult o.timeKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hadapter]

theorem keyBodySource_uuid (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hadapter : o.adapterKind = .ok .uuid) :
    keyBodySource o = textResult o.uuidKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hadapter]

theorem keyBodySource_enum (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hadapter : o.adapterKind = .ok .enumMember) :
    keyBodySource o = o.enumKey := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hadapter]

theorem keyBodySource_dataclass (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hadapter : o.adapterKind = .ok .dataclass) :
    keyBodySource o = .error .nonStringKeyType := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hadapter]

theorem keyBodySource_other (o : KeyBodyObs)
    (huni : o.unicodeType = false) (hnon : o.nonStrKeys = true)
    (hbool : o.boolType = false) (hnone : o.noneAddrMatch = false)
    (hlong : o.longType = false) (hfloat : o.floatType = false)
    (hadapter : o.adapterKind = .ok .other) :
    keyBodySource o = .error .nonStringKeyType := by
  unfold keyBodySource
  simp [huni, hnon, hbool, hnone, hlong, hfloat, hadapter]

def keyObsWithAdapter (k : Except SourceError KeyAdapterKind) (tz cap : Bool) :
    KeyBodyObs :=
  { unicodeType := false, nonStrKeys := true, nonStringKeyName := "key",
    boolType := false, trueAddrMatch := false, noneAddrMatch := false,
    longType := false, floatType := false, pythonCapable := cap,
    adapterKind := k, datetimeTz := tz, unicodeSpan := none,
    intKey := .ok "1", floatKey := .ok "1.5",
    dateKey := .ok "2020-01-02", datetimeKey := .ok "2020-01-02T03:04:05",
    timeKey := .ok "03:04:05", uuidKey := .ok "1234",
    enumKey := .ok { text := "Color.RED", owned := false } }

theorem witness_keyBody_adapterKind :
    keyBodySource (keyObsWithAdapter (.ok .date) false true) =
        .ok { text := "2020-01-02", owned := false } ∧
      keyBodySource (keyObsWithAdapter (.ok .datetime) true false) =
        .error .needsSnapshot ∧
      keyBodySource
          { keyObsWithAdapter (.ok .enumMember) false true with
            enumKey := .ok { text := "Color.RED", owned := true } } =
        .ok { text := "Color.RED", owned := true } ∧
      keyBodySource (keyObsWithAdapter (.ok .dataclass) false true) =
        .error .nonStringKeyType ∧
      keyBodySource (keyObsWithAdapter (.ok .other) false true) =
        .error .nonStringKeyType ∧
      keyBodySource (keyObsWithAdapter (.error .pyFailure) false true) =
        .error .pyFailure := by
  simp [keyBodySource, keyObsWithAdapter, textResult]

#print axioms keyBodySource_pin_shape
#print axioms keyBodySource_string
#print axioms keyBodySource_non_str_refused
#print axioms keyBodySource_bool
#print axioms keyBodySource_none
#print axioms keyBodySource_long
#print axioms keyBodySource_float
#print axioms keyBodySource_adapter_error
#print axioms keyBodySource_date
#print axioms keyBodySource_datetime_no_tz
#print axioms keyBodySource_datetime_needs_snapshot
#print axioms keyBodySource_time
#print axioms keyBodySource_uuid
#print axioms keyBodySource_enum
#print axioms keyBodySource_dataclass
#print axioms keyBodySource_other
#print axioms witness_keyBody_adapterKind

end Zjson.CPython
