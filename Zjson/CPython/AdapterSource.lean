/-
Source-level denotations for the shipped CPython adapter helpers
(`python/src/zigolean_json_ext.zig`) that are tractable without a full
interpreter semantics: `encodeInt`/`encodeScalar` object-layout dispatch,
`encodeIntSlow` and `unicodeSpanUncached` call wrappers, the
`raiseEncodeError` exception table, and the `encodeDocument` two-pass
capability retry.

Each slice is pinned by its exact source text and SHA-256 digest.  The models
keep the source branch order and outcomes explicit over observed layout,
pointer and CPython-API results; the remaining interpreter/allocator calls are
the external X4/X5 boundary and are named where they occur.  `Encoder.Checks`
verifies every source pin anchor and digest shape.
-/
import Zjson.CPython.LayoutSource
import Zjson.Theory.ZigSubset.Encoder.Relation
import LeanLLVM.JSON.ByteString

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

open Zjson.Theory.ZigSubset.Encoder
open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString

/-! ## Pinned source slices -/

/-- Exact text of `encodeInt`
(`python/src/zigolean_json_ext.zig:2922-2939`),
sha256 `50faec079be04034a376aec7bdec79568aedaa6ae90dcab4cea3ae53ee5be8e1`. -/
def encodeIntSourceText : String :=
  "inline fn encodeInt(ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {\n" ++
  "    if (!long_fast_path) return encodeIntSlow(ctx, obj);\n" ++
  "    const tag = longTag(obj);\n" ++
  "    const sign = tag & 3;\n" ++
  "    const count = tag >> 3;\n" ++
  "    if (count <= 3) {\n" ++
  "        if (sign == 1) return ctx.enc.intMagnitude(false, 0);\n" ++
  "        const digits = longDigits(obj);\n" ++
  "        var magnitude: u64 = digits[0];\n" ++
  "        if (count >= 2) magnitude |= @as(u64, digits[1]) << 30;\n" ++
  "        if (count >= 3) {\n" ++
  "            if (digits[2] > 15) return encodeIntSlow(ctx, obj);\n" ++
  "            magnitude |= @as(u64, digits[2]) << 60;\n" ++
  "        }\n" ++
  "        return ctx.enc.intMagnitude(sign == 2, magnitude);\n" ++
  "    }\n" ++
  "    return encodeIntSlow(ctx, obj);\n" ++
  "}\n"

def encodeIntSha256 : String :=
  "50faec079be04034a376aec7bdec79568aedaa6ae90dcab4cea3ae53ee5be8e1"

/-- Exact text of `encodeIntSlow`
(`python/src/zigolean_json_ext.zig:2964-2971`),
sha256 `2f7b924cee0205d9ff342e6830ac546a67e0659bf7026d0b7cb5337a9c5d87f2`. -/
def encodeIntSlowSourceText : String :=
  "fn encodeIntSlow(ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {\n" ++
  "    const text = PyObject_Str(obj) orelse return error.PyFailure;\n" ++
  "    defer Py_DecRef(text);\n" ++
  "    var len: isize = 0;\n" ++
  "    const p = PyUnicode_AsUTF8AndSize(text, &len) orelse return error.PyFailure;\n" ++
  "    if (len < 0) return error.PyFailure;\n" ++
  "    return ctx.enc.intDecimal(p[0..@intCast(len)]);\n" ++
  "}\n"

def encodeIntSlowSha256 : String :=
  "2f7b924cee0205d9ff342e6830ac546a67e0659bf7026d0b7cb5337a9c5d87f2"

/-- Exact text of `encodeScalar`
(`python/src/zigolean_json_ext.zig:2975-3000`),
sha256 `d32efe6654d818b17b0ec5b544ee24b3448eb6d67c0ac2dcd51f611dce663ff0`. -/
def encodeScalarSourceText : String :=
  "inline fn encodeScalar(ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!bool {\n" ++
  "    const t = obj.ob_type;\n" ++
  "    if (typeIs(t, @ptrCast(&PyLong_Type))) {\n" ++
  "        try encodeInt(ctx, obj);\n" ++
  "        return true;\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyUnicode_Type))) {\n" ++
  "        const span = unicodeSpan(obj) orelse return error.PyFailure;\n" ++
  "        try ctx.enc.stringValue(span);\n" ++
  "        return true;\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyBool_Type))) {\n" ++
  "        try ctx.enc.boolValue(obj == &_Py_TrueStruct);\n" ++
  "        return true;\n" ++
  "    }\n" ++
  "    if (typeIs(t, @ptrCast(&PyFloat_Type))) {\n" ++
  "        const head: *const PyFloatPrefix = @ptrCast(obj);\n" ++
  "        try ctx.enc.floatValue(head.ob_fval);\n" ++
  "        return true;\n" ++
  "    }\n" ++
  "    if (obj == &_Py_NoneStruct) {\n" ++
  "        try ctx.enc.nullValue();\n" ++
  "        return true;\n" ++
  "    }\n" ++
  "    return false;\n" ++
  "}\n"

def encodeScalarSha256 : String :=
  "d32efe6654d818b17b0ec5b544ee24b3448eb6d67c0ac2dcd51f611dce663ff0"

/-- Exact text of `unicodeSpanUncached`
(`python/src/zigolean_json_ext.zig:2896-2901`),
sha256 `db824c5d38a55ea448c666c4bbd82022e6b147860839661911d0cfbe832eb42c`. -/
def unicodeSpanUncachedSourceText : String :=
  "noinline fn unicodeSpanUncached(obj: *PyObject) ?[]const u8 {\n" ++
  "    var len: isize = 0;\n" ++
  "    const p = PyUnicode_AsUTF8AndSize(obj, &len) orelse return null;\n" ++
  "    if (len < 0) return null;\n" ++
  "    return p[0..@intCast(len)];\n" ++
  "}\n"

def unicodeSpanUncachedSha256 : String :=
  "db824c5d38a55ea448c666c4bbd82022e6b147860839661911d0cfbe832eb42c"

/-- Exact text of `raiseEncodeError`
(`python/src/zigolean_json_ext.zig:4399-4432`),
sha256 `337f0e583c273b654212ff4cd1c54d349a7bc5882f53967d83254b0873f325b7`. -/
def raiseEncodeErrorSourceText : String :=
  "fn raiseEncodeError(ctx: *EncodeCtx, err: json_encode.EncodeError) void {\n" ++
  "    switch (err) {\n" ++
  "        error.NoMemory => {\n" ++
  "            _ = PyErr_NoMemory();\n" ++
  "        },\n" ++
  "        error.UnsupportedType => {\n" ++
  "            _ = PyErr_Format(PyExc_TypeError, \"Object of type %s is not JSON serializable\", typeName(ctx.offender));\n" ++
  "        },\n" ++
  "        error.NonStringKey => {\n" ++
  "            _ = PyErr_Format(PyExc_TypeError, \"Dict keys must be str, not %s\", typeName(ctx.offender));\n" ++
  "        },\n" ++
  "        error.NonStringKeyType => PyErr_SetString(\n" ++
  "            PyExc_TypeError,\n" ++
  "            \"Dict key must be a type serializable with OPT_NON_STR_KEYS\",\n" ++
  "        ),\n" ++
  "        error.IntKeyRange => PyErr_SetString(\n" ++
  "            PyExc_TypeError,\n" ++
  "            \"Dict integer key must be within 64-bit range\",\n" ++
  "        ),\n" ++
  "        error.StrictInteger => PyErr_SetString(\n" ++
  "            PyExc_TypeError,\n" ++
  "            \"Integer exceeds 53-bit range\",\n" ++
  "        ),\n" ++
  "        error.CircularReference => PyErr_SetString(PyExc_ValueError, \"Circular reference detected\"),\n" ++
  "        error.DepthExceeded => PyErr_SetString(PyExc_ValueError, \"Nesting depth exceeds 1024\"),\n" ++
  "        error.NonFiniteFloat => PyErr_SetString(PyExc_ValueError, \"Out of range float values are not JSON compliant\"),\n" ++
  "        error.UnbalancedContainer => PyErr_SetString(PyExc_ValueError, \"unbalanced container\"),\n" ++
  "        error.TimeTzinfoSet => PyErr_SetString(PyExc_TypeError, \"datetime.time must not have tzinfo set\"),\n" ++
  "        error.DefaultRecursionLimit => PyErr_SetString(\n" ++
  "            PyExc_TypeError,\n" ++
  "            \"default serializer exceeds recursion limit\",\n" ++
  "        ),\n" ++
  "    }\n" ++
  "}\n"

def raiseEncodeErrorSha256 : String :=
  "337f0e583c273b654212ff4cd1c54d349a7bc5882f53967d83254b0873f325b7"

/-- Exact text of `encodeDocument`
(`python/src/zigolean_json_ext.zig:4537-4568`),
sha256 `f3569e817e7e4599741e465c86f99bd5c4a7e9de80f91519860e7eac314795a1`. -/
def encodeDocumentSourceText : String :=
  "fn encodeDocument(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    opts: json_encode.Options,\n" ++
  "    obj: ?*PyObject,\n" ++
  "    owner: ?json_encode.Owner,\n" ++
  ") EncodeFailure!void {\n" ++
  "    while (true) {\n" ++
  "        const attempt = if (opts.indent_2 or opts.non_str_keys or opts.sort_keys)\n" ++
  "            encodeValue(.options, ctx, obj)\n" ++
  "        else\n" ++
  "            encodeValue(.plain, ctx, obj);\n" ++
  "        attempt catch |err| {\n" ++
  "            if (err != error.NeedsSnapshot or ctx.python_capable) return err;\n" ++
  "            // The reference-holding walk reached an adapter before running\n" ++
  "            // Python.  Drop the partial document, the offending reference,\n" ++
  "            // and the open-guard state; the retry copies every container\n" ++
  "            // before its first interpreter call.\n" ++
  "            ctx.python_capable = true;\n" ++
  "            if (ctx.offender_owned) {\n" ++
  "                if (ctx.offender) |old| Py_DecRef(old);\n" ++
  "                ctx.offender = null;\n" ++
  "                ctx.offender_owned = false;\n" ++
  "            }\n" ++
  "            ctx.enc.buf.deinit();\n" ++
  "            if (owner) |o| ctx.enc.buf.setOwner(o);\n" ++
  "            ctx.enc.guard.reset();\n" ++
  "            ctx.default_depth = 0;\n" ++
  "            continue;\n" ++
  "        };\n" ++
  "        return;\n" ++
  "    }\n" ++
  "}\n"

def encodeDocumentSha256 : String :=
  "f3569e817e7e4599741e465c86f99bd5c4a7e9de80f91519860e7eac314795a1"

theorem adapterSource_pin_shape :
    encodeIntSha256.length = 64 ∧ encodeIntSlowSha256.length = 64 ∧
      encodeScalarSha256.length = 64 ∧ unicodeSpanUncachedSha256.length = 64 ∧
      raiseEncodeErrorSha256.length = 64 ∧ encodeDocumentSha256.length = 64 := by
  decide

/-! ## Integer fast-path dispatch -/

/-- The source `encodeInt` picks either the interpreter fallback or one
`intMagnitude` call from the tagged length word and up to three base-2^30
digits. -/
inductive IntEncodeAction where
  | slow
  | magnitude (negative : Bool) (magnitude : Nat)
deriving Repr, DecidableEq

def encodeIntSource (fast : Bool) (tag : Nat)
    (digits : Nat → Nat) : IntEncodeAction :=
  if fast = false then .slow
  else
    let sign := tag &&& 3
    let count := tag >>> 3
    if count ≤ 3 then
      if sign = 1 then .magnitude false 0
      else
        let d0 := digits 0
        let m2 := if 2 ≤ count then d0 ||| (digits 1 <<< 30) else d0
        if 3 ≤ count then
          if 15 < digits 2 then .slow
          else .magnitude (sign = 2) (m2 ||| (digits 2 <<< 60))
        else .magnitude (sign = 2) m2
    else .slow

theorem encodeIntSource_slow_of_not_fast {tag : Nat}
    {digits : Nat → Nat} :
    encodeIntSource false tag digits = .slow := by
  simp [encodeIntSource]

theorem encodeIntSource_zero_tag {digits : Nat → Nat} :
    encodeIntSource true 1 digits = .magnitude false 0 := by
  simp [encodeIntSource]

theorem witness_encodeInt_source :
    encodeIntSource false 0 (fun _ => 0) = .slow ∧
      encodeIntSource true 1 (fun _ => 0) = .magnitude false 0 ∧
      encodeIntSource true 8 (fun _ => 12345) = .magnitude false 12345 ∧
      encodeIntSource true 10 (fun _ => 12345) = .magnitude true 12345 := by
  decide

/-! ## `encodeIntSlow` wrapper -/

/-- The observed outcomes of the two CPython calls in `encodeIntSlow`. -/
structure EncodeIntSlowCalls where
  strResult : Option Nat
  utf8Result : Option (Nat × Int)
deriving Repr, DecidableEq

/-- The source outcome: `pyFailure` after releasing the acquired text
reference when one was obtained, or the `intDecimal` call on the decoded
length after releasing the text reference. -/
inductive SlowOutcome where
  | pyFailure (released : Option Nat)
  | intDecimal (released : Nat) (length : Nat)
deriving Repr, DecidableEq

def encodeIntSlowSource (calls : EncodeIntSlowCalls) : SlowOutcome :=
  match calls.strResult with
  | none => .pyFailure none
  | some ref =>
      match calls.utf8Result with
      | none => .pyFailure (some ref)
      | some (_, len) =>
          if len < 0 then .pyFailure (some ref)
          else .intDecimal ref len.toNat

theorem encodeIntSlow_source_denotation (calls : EncodeIntSlowCalls) :
    match calls.strResult with
    | none => encodeIntSlowSource calls = .pyFailure none
    | some ref =>
        match calls.utf8Result with
        | none => encodeIntSlowSource calls = .pyFailure (some ref)
        | some (_, len) =>
            if len < 0 then
              encodeIntSlowSource calls = .pyFailure (some ref)
            else
              encodeIntSlowSource calls = .intDecimal ref len.toNat := by
  cases calls with
  | mk str? utf8? =>
      cases str? with
      | none => rfl
      | some ref =>
          cases utf8? with
          | none => rfl
          | some p =>
              obtain ⟨ptr, len⟩ := p
              by_cases h : len < 0 <;> simp [encodeIntSlowSource, h]

theorem witness_encodeIntSlow_source :
    encodeIntSlowSource ⟨some 9, some (100, 3)⟩ = .intDecimal 9 3 ∧
      encodeIntSlowSource ⟨some 9, some (100, -1)⟩ = .pyFailure (some 9) ∧
      encodeIntSlowSource ⟨none, none⟩ = .pyFailure none := by
  decide

/-! ## `unicodeSpanUncached` wrapper -/

/-- The observed outcome of the interpreter call. -/
inductive Utf8Outcome where
  | null
  | ptrLen (ptr : Nat) (len : Int)
deriving Repr, DecidableEq

/-- The source wrapper returns the pointer/length span when the call succeeds
and its signed length is nonnegative, and `null` otherwise. -/
def unicodeSpanUncachedSource (utf8 : Utf8Outcome) : Option (Nat × Nat) :=
  match utf8 with
  | .null => none
  | .ptrLen ptr len => if len < 0 then none else some (ptr, len.toNat)

theorem unicodeSpanUncached_source_denotation (utf8 : Utf8Outcome) :
    match utf8 with
    | .null => unicodeSpanUncachedSource utf8 = none
    | .ptrLen ptr len =>
        if len < 0 then unicodeSpanUncachedSource utf8 = none
        else unicodeSpanUncachedSource utf8 = some (ptr, len.toNat) := by
  cases utf8 with
  | null => rfl
  | ptrLen ptr len =>
      by_cases h : len < 0 <;> simp [unicodeSpanUncachedSource, h]

theorem witness_unicodeSpanUncached_source :
    unicodeSpanUncachedSource (.ptrLen 100 6) = some (100, 6) ∧
      unicodeSpanUncachedSource (.ptrLen 100 (-1)) = none ∧
      unicodeSpanUncachedSource .null = none := by
  decide

/-! ## `raiseEncodeError` exception table -/

inductive EncodeErrorTag where
  | noMemory | unsupportedType | nonStringKey | nonStringKeyType | intKeyRange
  | strictInteger | circularReference | depthExceeded | nonFiniteFloat
  | unbalancedContainer | defaultRecursionLimit | timeTzinfoSet
deriving DecidableEq, Repr

inductive RaiseKind where
  | noMemory
  | formatTypeName (pre : String) (suf : String)
  | setTypeError (msg : String)
  | setValueError (msg : String)
deriving Repr, DecidableEq

structure RaisePlan where
  excClass : PyExceptionClass
  kind : RaiseKind
deriving Repr, DecidableEq

/-- The source switch table: each error constructor selects its CPython
exception class and either a fixed message or the `typeName(ctx.offender)`
formatting site. -/
def raiseEncodeErrorPlan : EncodeErrorTag → RaisePlan
  | .noMemory => ⟨.memoryError, .noMemory⟩
  | .unsupportedType =>
      ⟨.typeError, .formatTypeName "Object of type " " is not JSON serializable"⟩
  | .nonStringKey =>
      ⟨.typeError, .formatTypeName "Dict keys must be str, not " ""⟩
  | .nonStringKeyType =>
      ⟨.typeError, .setTypeError "Dict key must be a type serializable with OPT_NON_STR_KEYS"⟩
  | .intKeyRange =>
      ⟨.typeError, .setTypeError "Dict integer key must be within 64-bit range"⟩
  | .strictInteger =>
      ⟨.typeError, .setTypeError "Integer exceeds 53-bit range"⟩
  | .circularReference =>
      ⟨.valueError, .setValueError "Circular reference detected"⟩
  | .depthExceeded =>
      ⟨.valueError, .setValueError "Nesting depth exceeds 1024"⟩
  | .nonFiniteFloat =>
      ⟨.valueError, .setValueError "Out of range float values are not JSON compliant"⟩
  | .unbalancedContainer =>
      ⟨.valueError, .setValueError "unbalanced container"⟩
  | .timeTzinfoSet =>
      ⟨.typeError, .setTypeError "datetime.time must not have tzinfo set"⟩
  | .defaultRecursionLimit =>
      ⟨.typeError, .setTypeError "default serializer exceeds recursion limit"⟩

def RaisePlan.messageBytes (plan : RaisePlan) (offenderName : String) : Bytes :=
  match plan.kind with
  | .noMemory => empty
  | .formatTypeName pre suf => String.toUTF8 (pre ++ offenderName ++ suf)
  | .setTypeError msg => String.toUTF8 msg
  | .setValueError msg => String.toUTF8 msg

def EncodeErrorTag.toDumpsError (typeName : String) : EncodeErrorTag → DumpsError
  | .noMemory => .noMemory
  | .unsupportedType => .unsupportedType typeName
  | .nonStringKey => .nonStringKey typeName
  | .nonStringKeyType => .nonStringKeyType
  | .intKeyRange => .intKeyRange
  | .strictInteger => .strictInteger
  | .circularReference => .circularReference
  | .depthExceeded => .depthExceeded
  | .nonFiniteFloat => .nonFiniteFloat
  | .unbalancedContainer => .unbalancedContainer
  | .defaultRecursionLimit => .defaultRecursionLimit
  | .timeTzinfoSet => .timeTzinfoSet

theorem raiseEncodeErrorPlan_class_refines (tag : EncodeErrorTag) :
    (raiseEncodeErrorPlan tag).excClass =
      (tag.toDumpsError "object").exceptionClass := by
  cases tag <;>
    simp [EncodeErrorTag.toDumpsError, raiseEncodeErrorPlan,
      DumpsError.exceptionClass]

theorem raiseEncodeErrorPlan_message_refines (tag : EncodeErrorTag)
    (offenderName : String) :
    (raiseEncodeErrorPlan tag).messageBytes offenderName =
      (tag.toDumpsError offenderName).message := by
  cases tag with
  | noMemory =>
      simp [EncodeErrorTag.toDumpsError, raiseEncodeErrorPlan,
        RaisePlan.messageBytes, DumpsError.message]
  | unsupportedType =>
      simp [EncodeErrorTag.toDumpsError, raiseEncodeErrorPlan,
        RaisePlan.messageBytes, DumpsError.message]
  | nonStringKey =>
      simp [EncodeErrorTag.toDumpsError, raiseEncodeErrorPlan,
        RaisePlan.messageBytes, DumpsError.message]
  | nonStringKeyType | intKeyRange | strictInteger | circularReference |
    depthExceeded | nonFiniteFloat | unbalancedContainer | timeTzinfoSet |
    defaultRecursionLimit =>
      simp [EncodeErrorTag.toDumpsError, raiseEncodeErrorPlan,
        RaisePlan.messageBytes, DumpsError.message]

theorem witness_raiseEncodeError_plan :
    (raiseEncodeErrorPlan .noMemory).excClass = .memoryError ∧
      (raiseEncodeErrorPlan .nonFiniteFloat).excClass = .valueError ∧
      (raiseEncodeErrorPlan .strictInteger).excClass = .typeError ∧
      (raiseEncodeErrorPlan .unsupportedType).messageBytes "int" =
        String.toUTF8 ("Object of type " ++ "int" ++ " is not JSON serializable") := by
  simp [raiseEncodeErrorPlan, RaisePlan.messageBytes]

/-! ## `encodeDocument` capability retry -/

/-- The receiver fields the retry resets, plus a trace of the reference drops,
buffer deinit, guard reset and owner reinstall the retry performs. -/
structure DocCtxSource where
  pythonCapable : Bool
  offenderOwned : Bool
  offender : Option Nat
  defaultDepth : Nat
  releasedRefs : List Nat
  deinitCount : Nat
  guardResetCount : Nat
  ownerSetCount : Nat
deriving Repr, DecidableEq

def docRetryReset (ownerPresent : Bool) (ctx : DocCtxSource) : DocCtxSource :=
  let dropped := if ctx.offenderOwned = true then ctx.offender.toList else []
  { pythonCapable := true
    offenderOwned := false
    offender := if ctx.offenderOwned = true then none else ctx.offender
    defaultDepth := 0
    releasedRefs := ctx.releasedRefs ++ dropped
    deinitCount := ctx.deinitCount + 1
    guardResetCount := ctx.guardResetCount + 1
    ownerSetCount := ctx.ownerSetCount + if ownerPresent then 1 else 0 }

inductive DocOutcome where
  | ok (ctx : DocCtxSource)
  | error (err : SourceError) (ctx : DocCtxSource)
deriving Repr, DecidableEq

/-- The source two-pass retry control: one attempt; a `NeedsSnapshot` refusal
when not yet Python-capable resets the receiver and retries once with
`python_capable = true`, after which any result is final. -/
def encodeDocumentSource
    (optsFlags : Bool) (ownerPresent : Bool) (ctx : DocCtxSource)
    (run : DocCtxSource → Bool → Except SourceError Unit) : DocOutcome :=
  match run ctx optsFlags with
  | .ok () => .ok ctx
  | .error err =>
      if err ≠ .needsSnapshot ∨ ctx.pythonCapable = true then .error err ctx
      else
        let ctx1 := docRetryReset ownerPresent ctx
        match run ctx1 optsFlags with
        | .ok () => .ok ctx1
        | .error err2 => .error err2 ctx1

theorem encodeDocument_source_denotation
    (optsFlags : Bool) (ownerPresent : Bool) (ctx : DocCtxSource)
    (run : DocCtxSource → Bool → Except SourceError Unit) :
    encodeDocumentSource optsFlags ownerPresent ctx run =
      match run ctx optsFlags with
      | .ok () => .ok ctx
      | .error err =>
          if err ≠ .needsSnapshot ∨ ctx.pythonCapable = true then .error err ctx
          else
            let ctx1 := docRetryReset ownerPresent ctx
            match run ctx1 optsFlags with
            | .ok () => .ok ctx1
            | .error err2 => .error err2 ctx1 := rfl

theorem encodeDocument_retry_capability
    (optsFlags : Bool) (ownerPresent : Bool) (ctx : DocCtxSource)
    (run : DocCtxSource → Bool → Except SourceError Unit)
    (h1 : run ctx optsFlags = .error .needsSnapshot)
    (hcap : ctx.pythonCapable = false) :
    encodeDocumentSource optsFlags ownerPresent ctx run =
      let ctx1 := docRetryReset ownerPresent ctx
      match run ctx1 optsFlags with
      | .ok () => .ok ctx1
      | .error err2 => .error err2 ctx1 := by
  simp [encodeDocument_source_denotation, h1, hcap]

theorem witness_encodeDocument_preserves_unowned_offender :
    let ctx : DocCtxSource :=
      { pythonCapable := false, offenderOwned := false, offender := some 7,
        defaultDepth := 4, releasedRefs := [], deinitCount := 0,
        guardResetCount := 0, ownerSetCount := 0 }
    let run : DocCtxSource → Bool → Except SourceError Unit :=
      fun c _ => if c.pythonCapable then .ok () else .error .needsSnapshot
    encodeDocumentSource true false ctx run =
      .ok { pythonCapable := true, offenderOwned := false, offender := some 7,
            defaultDepth := 0, releasedRefs := [], deinitCount := 1,
            guardResetCount := 1, ownerSetCount := 0 } := by
  decide

theorem witness_encodeDocument_retry :
    let ctx : DocCtxSource :=
      { pythonCapable := false, offenderOwned := true, offender := some 7,
        defaultDepth := 4, releasedRefs := [], deinitCount := 0,
        guardResetCount := 0, ownerSetCount := 0 }
    let run : DocCtxSource → Bool → Except SourceError Unit :=
      fun c _ => if c.pythonCapable then .ok () else .error .needsSnapshot
    encodeDocumentSource true true ctx run =
      .ok { pythonCapable := true, offenderOwned := false, offender := none,
            defaultDepth := 0, releasedRefs := [7], deinitCount := 1,
            guardResetCount := 1, ownerSetCount := 1 } := by
  decide

/-! ## `encodeScalar` dispatch -/

/-- The object/layout observations `encodeScalar` reads: the object and type
symbol addresses, `ob_type`, the three type-object pointers and the two static
object addresses, the tagged long word and digits, the `unicodeSpan` result, and
the raw float word. -/
structure ScalarObs where
  objAddr : Nat
  obType : Option Nat
  longTypeAddr : Nat
  strTypeAddr : Nat
  boolTypeAddr : Nat
  floatTypeAddr : Nat
  trueAddr : Nat
  noneAddr : Nat
  fastPath : Bool
  tag : Nat
  digits : Nat → Nat
  unicodeSpan? : Option SpanRef
  floatBits : Nat

inductive ScalarDispatch where
  | intAction (a : IntEncodeAction)
  | stringAction (span : SpanRef)
  | boolAction (value : Bool)
  | floatAction (bits : Nat)
  | nullAction
  | stringFailure
  | decline
deriving Repr, DecidableEq

def encodeScalarDispatch (obs : ScalarObs) : ScalarDispatch :=
  if obs.obType = some obs.longTypeAddr then
    .intAction (encodeIntSource obs.fastPath obs.tag obs.digits)
  else if obs.obType = some obs.strTypeAddr then
    match obs.unicodeSpan? with
    | none => .stringFailure
    | some span => .stringAction span
  else if obs.obType = some obs.boolTypeAddr then
    .boolAction (obs.objAddr = obs.trueAddr)
  else if obs.obType = some obs.floatTypeAddr then
    .floatAction obs.floatBits
  else if obs.objAddr = obs.noneAddr then .nullAction
  else .decline

/-- The source `encodeScalar` with the receiver method calls abstracted as the
handler relations they invoke (`encodeInt`, `stringValue`, `boolValue`,
`floatValue`, `nullValue`). -/
def encodeScalarSource
    (obs : ScalarObs)
    (runInt : IntEncodeAction → Except SourceError Unit)
    (runString : SpanRef → Except SourceError Unit)
    (runBool : Bool → Except SourceError Unit)
    (runFloat : Nat → Except SourceError Unit)
    (runNull : Except SourceError Unit) : Except SourceError Bool :=
  match encodeScalarDispatch obs with
  | .intAction a =>
      match runInt a with
      | .ok () => .ok true
      | .error err => .error err
  | .stringAction span =>
      match runString span with
      | .ok () => .ok true
      | .error err => .error err
  | .boolAction value =>
      match runBool value with
      | .ok () => .ok true
      | .error err => .error err
  | .floatAction bits =>
      match runFloat bits with
      | .ok () => .ok true
      | .error err => .error err
  | .nullAction =>
      match runNull with
      | .ok () => .ok true
      | .error err => .error err
  | .stringFailure => .error .pyFailure
  | .decline => .ok false

theorem encodeScalar_dispatch_long (obs : ScalarObs)
    (h : obs.obType = some obs.longTypeAddr) :
    encodeScalarDispatch obs =
      .intAction (encodeIntSource obs.fastPath obs.tag obs.digits) := by
  unfold encodeScalarDispatch
  rw [if_pos h]

theorem encodeScalar_dispatch_string (obs : ScalarObs)
    (h : obs.obType ≠ some obs.longTypeAddr)
    (h2 : obs.obType = some obs.strTypeAddr) :
    encodeScalarDispatch obs =
      match obs.unicodeSpan? with
      | none => .stringFailure
      | some span => .stringAction span := by
  unfold encodeScalarDispatch
  rw [if_neg h, if_pos h2]

theorem encodeScalar_dispatch_bool (obs : ScalarObs)
    (h : obs.obType ≠ some obs.longTypeAddr)
    (h2 : obs.obType ≠ some obs.strTypeAddr)
    (h3 : obs.obType = some obs.boolTypeAddr) :
    encodeScalarDispatch obs = .boolAction (obs.objAddr = obs.trueAddr) := by
  unfold encodeScalarDispatch
  rw [if_neg h, if_neg h2, if_pos h3]

theorem encodeScalar_dispatch_float (obs : ScalarObs)
    (h : obs.obType ≠ some obs.longTypeAddr)
    (h2 : obs.obType ≠ some obs.strTypeAddr)
    (h3 : obs.obType ≠ some obs.boolTypeAddr)
    (h4 : obs.obType = some obs.floatTypeAddr) :
    encodeScalarDispatch obs = .floatAction obs.floatBits := by
  unfold encodeScalarDispatch
  rw [if_neg h, if_neg h2, if_neg h3, if_pos h4]

theorem encodeScalar_dispatch_null (obs : ScalarObs)
    (h : obs.obType ≠ some obs.longTypeAddr)
    (h2 : obs.obType ≠ some obs.strTypeAddr)
    (h3 : obs.obType ≠ some obs.boolTypeAddr)
    (h4 : obs.obType ≠ some obs.floatTypeAddr)
    (h5 : obs.objAddr = obs.noneAddr) :
    encodeScalarDispatch obs = .nullAction := by
  unfold encodeScalarDispatch
  rw [if_neg h, if_neg h2, if_neg h3, if_neg h4, if_pos h5]

theorem encodeScalar_dispatch_decline (obs : ScalarObs)
    (h : obs.obType ≠ some obs.longTypeAddr)
    (h2 : obs.obType ≠ some obs.strTypeAddr)
    (h3 : obs.obType ≠ some obs.boolTypeAddr)
    (h4 : obs.obType ≠ some obs.floatTypeAddr)
    (h5 : obs.objAddr ≠ obs.noneAddr) :
    encodeScalarDispatch obs = .decline := by
  unfold encodeScalarDispatch
  rw [if_neg h, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

theorem encodeScalar_source_denotation
    (obs : ScalarObs)
    (runInt : IntEncodeAction → Except SourceError Unit)
    (runString : SpanRef → Except SourceError Unit)
    (runBool : Bool → Except SourceError Unit)
    (runFloat : Nat → Except SourceError Unit)
    (runNull : Except SourceError Unit) :
    encodeScalarSource obs runInt runString runBool runFloat runNull =
      match encodeScalarDispatch obs with
      | .intAction a =>
          match runInt a with
          | .ok () => .ok true
          | .error err => .error err
      | .stringAction span =>
          match runString span with
          | .ok () => .ok true
          | .error err => .error err
      | .boolAction value =>
          match runBool value with
          | .ok () => .ok true
          | .error err => .error err
      | .floatAction bits =>
          match runFloat bits with
          | .ok () => .ok true
          | .error err => .error err
      | .nullAction =>
          match runNull with
          | .ok () => .ok true
          | .error err => .error err
      | .stringFailure => .error .pyFailure
      | .decline => .ok false := rfl

theorem encodeScalar_source_handles_long
    (obs : ScalarObs) (h : obs.obType = some obs.longTypeAddr)
    (runInt : IntEncodeAction → Except SourceError Unit)
    (runString : SpanRef → Except SourceError Unit)
    (runBool : Bool → Except SourceError Unit)
    (runFloat : Nat → Except SourceError Unit)
    (runNull : Except SourceError Unit) :
    encodeScalarSource obs runInt runString runBool runFloat runNull =
      match runInt (encodeIntSource obs.fastPath obs.tag obs.digits) with
      | .ok () => .ok true
      | .error err => .error err := by
  simp [encodeScalar_source_denotation,
    encodeScalar_dispatch_long obs h]

theorem encodeScalar_source_string_failure
    (obs : ScalarObs)
    (h : obs.obType ≠ some obs.longTypeAddr)
    (h2 : obs.obType = some obs.strTypeAddr)
    (hnone : obs.unicodeSpan? = none)
    (runInt : IntEncodeAction → Except SourceError Unit)
    (runString : SpanRef → Except SourceError Unit)
    (runBool : Bool → Except SourceError Unit)
    (runFloat : Nat → Except SourceError Unit)
    (runNull : Except SourceError Unit) :
    encodeScalarSource obs runInt runString runBool runFloat runNull =
      .error .pyFailure := by
  simp [encodeScalar_source_denotation,
    encodeScalar_dispatch_string obs h h2, hnone]

theorem encodeScalar_source_declines
    (obs : ScalarObs)
    (h : obs.obType ≠ some obs.longTypeAddr)
    (h2 : obs.obType ≠ some obs.strTypeAddr)
    (h3 : obs.obType ≠ some obs.boolTypeAddr)
    (h4 : obs.obType ≠ some obs.floatTypeAddr)
    (h5 : obs.objAddr ≠ obs.noneAddr)
    (runInt : IntEncodeAction → Except SourceError Unit)
    (runString : SpanRef → Except SourceError Unit)
    (runBool : Bool → Except SourceError Unit)
    (runFloat : Nat → Except SourceError Unit)
    (runNull : Except SourceError Unit) :
    encodeScalarSource obs runInt runString runBool runFloat runNull =
      .ok false := by
  simp [encodeScalar_source_denotation,
    encodeScalar_dispatch_decline obs h h2 h3 h4 h5]

/-- The layout-indexed byte reads of the scalar dispatch: `ob_type` at the
object type-field offset, the long tag and digits at their measured offsets,
and the float value at the float value-field offset. -/
def scalarObsOfByteView
    (L : CpythonLayout) (v : ByteView) (objAddr : Nat)
    (longTypeAddr strTypeAddr boolTypeAddr floatTypeAddr trueAddr noneAddr : Nat)
    (fastPath : Bool) (span? : Option SpanRef) : ScalarObs :=
  { objAddr := objAddr
    obType := optPtrOfWord (readLEBytes v.bytes L.object.typeOffset 8)
    longTypeAddr := longTypeAddr
    strTypeAddr := strTypeAddr
    boolTypeAddr := boolTypeAddr
    floatTypeAddr := floatTypeAddr
    trueAddr := trueAddr
    noneAddr := noneAddr
    fastPath := fastPath
    tag := readLEBytes v.bytes L.long.tagOffset 8
    digits := fun k => readLEBytes v.bytes (L.long.digitsOffset + L.long.digitSize * k) 4
    unicodeSpan? := span?
    floatBits := readLEBytes v.bytes L.float.valueOffset 8 }

/-- The same observations with the shipped literal offsets 8, 16, 24, 4 and
16. -/
def scalarObsOfLiteralBytes
    (v : ByteView) (objAddr : Nat)
    (longTypeAddr strTypeAddr boolTypeAddr floatTypeAddr trueAddr noneAddr : Nat)
    (fastPath : Bool) (span? : Option SpanRef) : ScalarObs :=
  { objAddr := objAddr
    obType := optPtrOfWord (readLEBytes v.bytes 8 8)
    longTypeAddr := longTypeAddr
    strTypeAddr := strTypeAddr
    boolTypeAddr := boolTypeAddr
    floatTypeAddr := floatTypeAddr
    trueAddr := trueAddr
    noneAddr := noneAddr
    fastPath := fastPath
    tag := readLEBytes v.bytes 16 8
    digits := fun k => readLEBytes v.bytes (24 + 4 * k) 4
    unicodeSpan? := span?
    floatBits := readLEBytes v.bytes 16 8 }

theorem scalarObs_byte_layout_eq (L : CpythonLayout) (hL : L.Assumptions)
    (v : ByteView) (objAddr : Nat)
    (longTypeAddr strTypeAddr boolTypeAddr floatTypeAddr trueAddr noneAddr : Nat)
    (fastPath : Bool) (span? : Option SpanRef) :
    scalarObsOfByteView L v objAddr longTypeAddr strTypeAddr boolTypeAddr
        floatTypeAddr trueAddr noneAddr fastPath span? =
      scalarObsOfLiteralBytes v objAddr longTypeAddr strTypeAddr boolTypeAddr
        floatTypeAddr trueAddr noneAddr fastPath span? := by
  obtain ⟨hObj, -, hFloat, hLong, -, -, -, -, -, -⟩ := hL
  obtain ⟨-, -, hTypeOff, -, -⟩ := hObj
  obtain ⟨-, hValOff, -⟩ := hFloat
  obtain ⟨hTagOff, -, hDigitsOff, hDigitSize, -, -, -, -, -, -, -⟩ := hLong
  unfold scalarObsOfByteView scalarObsOfLiteralBytes
  rw [hTypeOff, hTagOff, hDigitsOff, hDigitSize, hValOff]

/-- Concrete scalar dispatch witnesses: long zero, boolean, float, None,
string span and declined non-scalar. -/
theorem witness_encodeScalar_dispatch :
    let obsLong : ScalarObs :=
      ⟨0, some 11, 11, 12, 13, 14, 15, 16, true, 1, fun _ => 0, none, 0⟩
    let obsStr : ScalarObs :=
      ⟨0, some 12, 11, 12, 13, 14, 15, 16, true, 0, fun _ => 0,
       some { start := 40, length := 3 }, 0⟩
    let obsBool : ScalarObs :=
      ⟨15, some 13, 11, 12, 13, 14, 15, 16, true, 0, fun _ => 0, none, 0⟩
    let obsFloat : ScalarObs :=
      ⟨0, some 14, 11, 12, 13, 14, 15, 16, true, 0, fun _ => 0, none, 7⟩
    let obsNone : ScalarObs :=
      ⟨16, some 99, 11, 12, 13, 14, 15, 16, true, 0, fun _ => 0, none, 0⟩
    let obsOther : ScalarObs :=
      ⟨99, some 98, 11, 12, 13, 14, 15, 16, true, 0, fun _ => 0, none, 0⟩
    encodeScalarDispatch obsLong = .intAction (.magnitude false 0) ∧
      encodeScalarDispatch obsStr =
        .stringAction { start := 40, length := 3 } ∧
      encodeScalarDispatch obsBool = .boolAction true ∧
      encodeScalarDispatch obsFloat = .floatAction 7 ∧
      encodeScalarDispatch obsNone = .nullAction ∧
      encodeScalarDispatch obsOther = .decline := by
  decide

#print axioms adapterSource_pin_shape
#print axioms encodeIntSource_slow_of_not_fast
#print axioms encodeIntSource_zero_tag
#print axioms witness_encodeInt_source
#print axioms encodeIntSlow_source_denotation
#print axioms witness_encodeIntSlow_source
#print axioms unicodeSpanUncached_source_denotation
#print axioms witness_unicodeSpanUncached_source
#print axioms raiseEncodeErrorPlan_class_refines
#print axioms raiseEncodeErrorPlan_message_refines
#print axioms witness_raiseEncodeError_plan
#print axioms encodeDocument_source_denotation
#print axioms encodeDocument_retry_capability
#print axioms witness_encodeDocument_retry
#print axioms witness_encodeDocument_preserves_unowned_offender
#print axioms encodeScalar_dispatch_long
#print axioms encodeScalar_dispatch_string
#print axioms encodeScalar_dispatch_bool
#print axioms encodeScalar_dispatch_float
#print axioms encodeScalar_dispatch_null
#print axioms encodeScalar_dispatch_decline
#print axioms encodeScalar_source_denotation
#print axioms encodeScalar_source_handles_long
#print axioms encodeScalar_source_string_failure
#print axioms encodeScalar_source_declines
#print axioms scalarObs_byte_layout_eq
#print axioms witness_encodeScalar_dispatch

end Zjson.CPython
