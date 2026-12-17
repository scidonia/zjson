/-
Source-level CPython entry denotation and call-boundary closure for the shipped
`zigolean_json_ext.zig` adapter.

This module pins `typeName` (`json_ext.zig:1452-1456`) and the METH_FASTCALL
entry `pyDumps` (`:4575-4687`) by exact source text and SHA-256 digest, models
their branch order over abstract CPython call/argument observations, and proves
the six CPython call-boundary closure statements for the already source-pinned
`encodeIntSlow`, `raiseEncodeError`, `unicodeSpanUncached`, `optionFromObject`,
`snapshotRefs` and `releaseRefs` rows.  The observations themselves (CPython
3.12 ABI object/type reads, interpreter calls, pending exceptions, allocator
outcomes and argument tuple reads) remain the explicit external X4 boundary.
`Encoder.Checks` verifies the source pin anchors and digest shapes.
-/
import Zjson.CPython.AdapterSource
import Zjson.CPython.AdapterRefinement
import Zjson.CPython.SinkSource
import Zjson.Theory.ZigSubset.Encoder.OptionsSource
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.Python.Dumps

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

open Zjson.Theory.ZigSubset.Encoder
open Zjson.Python.Dumps

/-! ## `typeName` pin and model -/

/-- Exact text of `typeName`
(`python/src/zigolean_json_ext.zig:1452-1456`),
sha256 `93f8bdc568989f9416c8ba1c049c4ac648600e7708a3ed692aaef241d31b296f`. -/
def typeNameSourceText : String :=
  "fn typeName(obj: ?*PyObject) [*:0]const u8 {\n" ++
  "    const o = obj orelse return \"object\";\n" ++
  "    const t: *const PyTypeNamePrefix = @ptrCast(@alignCast(o.ob_type orelse return \"object\"));\n" ++
  "    return t.tp_name;\n" ++
  "}\n"

def typeNameSha256 : String :=
  "93f8bdc568989f9416c8ba1c049c4ac648600e7708a3ed692aaef241d31b296f"

theorem typeName_pin_shape :
    typeNameSourceText.length > 0 ∧ typeNameSha256.length = 64 := by
  decide

inductive TypeNameObs
  | missingObject
  | missingTypeObject
  | named (name : String)
deriving Repr, DecidableEq

def typeNameSource : TypeNameObs → String
  | .missingObject => "object"
  | .missingTypeObject => "object"
  | .named name => name

theorem typeName_source_denotation (o : TypeNameObs) :
    typeNameSource o =
      (match o with
       | .missingObject => "object"
       | .missingTypeObject => "object"
       | .named name => name) := rfl

theorem typeName_missing_object :
    typeNameSource .missingObject = "object" := rfl

theorem typeName_missing_type_object :
    typeNameSource .missingTypeObject = "object" := rfl

theorem typeName_present (name : String) :
    typeNameSource (.named name) = name := rfl

theorem witness_typeName_source :
    typeNameSource .missingObject = "object" ∧
      typeNameSource .missingTypeObject = "object" ∧
      typeNameSource (.named "int") = "int" := by
  decide

/-! ## `pyDumps` entry pin and model -/

/-- Exact text of `pyDumps`
(`python/src/zigolean_json_ext.zig:4575-4687`),
sha256 `13d97a1b324b6475b9f98fc1283b23e762c842c92f49f552f4e3267f1429bfb5`. -/
private def pyDumpsSourceTextTail : String :=
  "        _ = PyErr_Format(\n" ++
  "            PyExc_TypeError,\n" ++
  "            \"dumps() takes from 1 to 3 positional arguments but %zd were given\",\n" ++
  "            nargs,\n" ++
  "        );\n" ++
  "        return null;\n" ++
  "    }\n" ++
  "    var default_obj: ?*PyObject = if (nargs >= 2) args[1] else null;\n" ++
  "    var option_obj: ?*PyObject = if (nargs >= 3) args[2] else null;\n" ++
  "    if (kwnames) |names| {\n" ++
  "        const count = PyTuple_Size(names);\n" ++
  "        if (count < 0) return null;\n" ++
  "        var i: isize = 0;\n" ++
  "        while (i < count) : (i += 1) {\n" ++
  "            const name = PyTuple_GetItem(names, i) orelse return null;\n" ++
  "            const span = unicodeSpan(name) orelse return null;\n" ++
  "            if (std.mem.eql(u8, span, \"default\")) {\n" ++
  "                if (nargs >= 2) {\n" ++
  "                    PyErr_SetString(PyExc_TypeError, \"dumps() got multiple values for argument 'default'\");\n" ++
  "                    return null;\n" ++
  "                }\n" ++
  "                default_obj = args[@intCast(nargs + i)];\n" ++
  "            } else if (std.mem.eql(u8, span, \"option\")) {\n" ++
  "                if (nargs >= 3) {\n" ++
  "                    PyErr_SetString(PyExc_TypeError, \"dumps() got multiple values for argument 'option'\");\n" ++
  "                    return null;\n" ++
  "                }\n" ++
  "                option_obj = args[@intCast(nargs + i)];\n" ++
  "            } else {\n" ++
  "                _ = PyErr_Format(\n" ++
  "                    PyExc_TypeError,\n" ++
  "                    \"dumps() got an unexpected keyword argument '%.*s'\",\n" ++
  "                    @as(c_int, @intCast(span.len)),\n" ++
  "                    span.ptr,\n" ++
  "                );\n" ++
  "                return null;\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n" ++
  "    if (nargs == 0) {\n" ++
  "        PyErr_SetString(PyExc_TypeError, \"dumps() missing 1 required positional argument: 'obj'\");\n" ++
  "        return null;\n" ++
  "    }\n" ++
  "    const opts = optionFromObject(option_obj) orelse return null;\n" ++
  "    // A `default` that is not callable is not an error: orjson ignores it.\n" ++
  "    const default_callable: ?*PyObject =\n" ++
  "        if (default_obj != null and PyCallable_Check(default_obj) != 0) default_obj else null;\n" ++
  "    // The encoder's guard arrays are large and only the slots a container\n" ++
  "    // opens are ever read, so the context starts undefined and its live\n" ++
  "    // fields are written one by one.  A struct literal here would copy\n" ++
  "    // fourteen kilobytes of defaults on every call.\n" ++
  "    var ctx: EncodeCtx = undefined;\n" ++
  "    ctx.enc.buf.reset();\n" ++
  "    ctx.enc.guard.reset();\n" ++
  "    ctx.enc.opts = opts;\n" ++
  "    ctx.offender = null;\n" ++
  "    ctx.offender_owned = false;\n" ++
  "    ctx.default = default_callable;\n" ++
  "    ctx.default_depth = 0;\n" ++
  "    ctx.type_cache = .{};\n" ++
  "    ctx.epoch = 0;\n" ++
  "    ctx.hot_ty_addr = 0;\n" ++
  "    ctx.hot_kind = .other;\n" ++
  "    ctx.enum_cache_ready = false;\n" ++
  "    // A document that reaches no adapter and never calls `default` cannot run\n" ++
  "    // Python, so it needs no container snapshot.  A callable `default` may run\n" ++
  "    // on any member, so it starts with the copied walk; an adapter aborts the\n" ++
  "    // reference-holding walk at its first call site and the document is\n" ++
  "    // walked again with members copied.  Plain documents therefore pay no\n" ++
  "    // capability walk of their own.\n" ++
  "    ctx.python_capable = default_callable != null;\n" ++
  "    var bytes_sink: BytesSink = .{};\n" ++
  "    const owner: ?json_encode.Owner = if (bytes_sink_ready) .{\n" ++
  "        .ctx = @ptrCast(&bytes_sink),\n" ++
  "        .grow = &BytesSink.grow,\n" ++
  "        .release = &BytesSink.release,\n" ++
  "    } else null;\n" ++
  "    if (owner) |o| ctx.enc.buf.setOwner(o);\n" ++
  "    defer ctx.enc.deinit();\n" ++
  "    defer releaseTypeCache(&ctx.type_cache);\n" ++
  "    defer if (ctx.offender_owned) Py_DecRef(ctx.offender);\n" ++
  "    encodeDocument(&ctx, opts, args[0], owner) catch |err| switch (err) {\n" ++
  "        // The retrying walk cannot ask for another retry.\n" ++
  "        error.NeedsSnapshot => {\n" ++
  "            PyErr_SetString(PyExc_ValueError, \"dumps() snapshot retry did not converge\");\n" ++
  "            return null;\n" ++
  "        },\n" ++
  "        // The interpreter's exception is already set and must not be replaced.\n" ++
  "        error.PyFailure => return null,\n" ++
  "        else => {\n" ++
  "            raiseEncodeError(&ctx, @errorCast(err));\n" ++
  "            return null;\n" ++
  "        },\n" ++
  "    };\n" ++
  "    if (opts.append_newline) {\n" ++
  "        ctx.enc.buf.appendByte('\\n') catch {\n" ++
  "            _ = PyErr_NoMemory();\n" ++
  "            return null;\n" ++
  "        };\n" ++
  "    }\n" ++
  "\n" ++
  "    // A document small enough to stay in the inline span has no bytes object\n" ++
  "    // yet; everything larger was written into the object the sink owns, and\n" ++
  "    // is only trimmed to length here.\n" ++
  "    if (bytes_sink.obj == null) {\n" ++
  "        const text = ctx.enc.buf.bytes();\n" ++
  "        return PyBytes_FromStringAndSize(text.ptr, @intCast(text.len));\n" ++
  "    }\n" ++
  "    if (!bytes_sink.finish(ctx.enc.buf.len)) return null;\n" ++
  "    return bytes_sink.take();\n" ++
  "}\n"

def pyDumpsSourceText : String :=
  ("fn pyDumps(_: ?*PyObject, args: [*]const ?*PyObject, nargs: isize, kwnames: ?*PyObject) callconv(.c) ?*PyObject {\n" ++
   "    if (nargs > 3) {\n") ++
  pyDumpsSourceTextTail

def pyDumpsSha256 : String :=
  "13d97a1b324b6475b9f98fc1283b23e762c842c92f49f552f4e3267f1429bfb5"

theorem pyDumps_pin_shape :
    pyDumpsSourceText.length > 0 ∧ pyDumpsSha256.length = 64 := by
  constructor
  · unfold pyDumpsSourceText
    simp only [String.length_append]
    have h1 : ("fn pyDumps(_: ?*PyObject, args: [*]const ?*PyObject, nargs: isize, kwnames: ?*PyObject) callconv(.c) ?*PyObject {\n").length > 0 := by decide
    omega
  · decide

inductive KwItemObs
  | itemMissing
  | spanMissing
  | span (bytes : List UInt8)
deriving Repr, DecidableEq

inductive EntryReject
  | arity (nargs : Nat)
  | tupleSize
  | kwItem
  | kwSpan
  | duplicateDefault
  | duplicateOption
  | unexpectedKw (bytes : List UInt8)
  | missingObj
  | optionFailure
  | needsSnapshotError
  | pyFailure
  | encodeRefusal (err : SourceError)
  | newlineFailure
  | sinkFinishFailure
deriving Repr, DecidableEq

structure PyDumpsObs where
  nargs : Nat
  arg : Nat → Nat
  kwPresent : Bool
  kwCount : Option Nat
  kwItem : Nat → KwItemObs
  optionResult : Option Nat → Option SourceOptions
  callable : Option Nat → Bool
  encode : Except SourceError Unit
  appendNewline : Except SourceError Unit
  bytesSinkReady : Bool
  sinkObjPresent : Bool
  sinkFinishOk : Bool
  sinkTake : Option Nat
  bufferTextLen : Nat

inductive PyDumpsOutcome
  | reject (e : EntryReject)
  | inlineReturn (opts : SourceOptions) (defaultCallable : Option Nat)
      (ownerPresent : Bool) (newline : Bool) (textLen : Nat)
  | sinkReturn (opts : SourceOptions) (defaultCallable : Option Nat)
      (ownerPresent : Bool) (newline : Bool) (obj : Option Nat)
deriving Repr, DecidableEq

def defaultKwBytes : List UInt8 := [0x64, 0x65, 0x66, 0x61, 0x75, 0x6C, 0x74]
def optionKwBytes : List UInt8 := [0x6F, 0x70, 0x74, 0x69, 0x6F, 0x6E]

def kwLoop (obs : PyDumpsObs) (defaultOpt optionOpt : Option Nat) :
    List Nat → Except EntryReject (Option Nat × Option Nat)
  | [] => .ok (defaultOpt, optionOpt)
  | i :: rest =>
      match obs.kwItem i with
      | .itemMissing => .error .kwItem
      | .spanMissing => .error .kwSpan
      | .span bytes =>
          if bytes = defaultKwBytes then
            if obs.nargs ≥ 2 then
              .error .duplicateDefault
            else
              kwLoop obs (some (obs.arg (obs.nargs + i))) optionOpt rest
          else if bytes = optionKwBytes then
            if obs.nargs ≥ 3 then
              .error .duplicateOption
            else
              kwLoop obs defaultOpt (some (obs.arg (obs.nargs + i))) rest
          else
            .error (.unexpectedKw bytes)

def pyDumpsInitDefault (obs : PyDumpsObs) : Option Nat :=
  if obs.nargs ≥ 2 then some (obs.arg 1) else none

def pyDumpsInitOption (obs : PyDumpsObs) : Option Nat :=
  if obs.nargs ≥ 3 then some (obs.arg 2) else none

def pyDumpsKeywordStage (obs : PyDumpsObs) (defaultOpt optionOpt : Option Nat) :
    Except EntryReject (Option Nat × Option Nat) :=
  if obs.kwPresent then
    match obs.kwCount with
    | none => .error .tupleSize
    | some count => kwLoop obs defaultOpt optionOpt (List.range count)
  else
    .ok (defaultOpt, optionOpt)

def pyDumpsDefaultCallable (obs : PyDumpsObs) : Option Nat → Option Nat
  | none => none
  | some d => if obs.callable (some d) then some d else none

def pyDumpsEncodeError : SourceError → EntryReject
  | .needsSnapshot => .needsSnapshotError
  | .pyFailure => .pyFailure
  | err => .encodeRefusal err

def pyDumpsTail (obs : PyDumpsObs) (opts : SourceOptions)
    (defaultCallable : Option Nat) (ownerPresent : Bool) : PyDumpsOutcome :=
  match obs.encode with
  | .error err => .reject (pyDumpsEncodeError err)
  | .ok () =>
      let newline? :=
        if opts.appendNewline then
          match obs.appendNewline with
          | .ok () => some true
          | .error _ => none
        else some false
      match newline? with
      | none => .reject .newlineFailure
      | some newline =>
          if obs.sinkObjPresent = false then
            .inlineReturn opts defaultCallable ownerPresent newline obs.bufferTextLen
          else if obs.sinkFinishOk = false then
            .reject .sinkFinishFailure
          else
            .sinkReturn opts defaultCallable ownerPresent newline obs.sinkTake

def pyDumpsSource (obs : PyDumpsObs) : PyDumpsOutcome :=
  if obs.nargs > 3 then
    .reject (.arity obs.nargs)
  else
    match pyDumpsKeywordStage obs (pyDumpsInitDefault obs) (pyDumpsInitOption obs) with
    | .error e => .reject e
    | .ok (defaultObj, optionObj) =>
        if obs.nargs = 0 then
          .reject .missingObj
        else
          match obs.optionResult optionObj with
          | none => .reject .optionFailure
          | some opts =>
              pyDumpsTail obs opts (pyDumpsDefaultCallable obs defaultObj)
                obs.bytesSinkReady

theorem pyDumps_source_denotation (obs : PyDumpsObs) :
    pyDumpsSource obs =
      (if obs.nargs > 3 then
        .reject (.arity obs.nargs)
      else
        match pyDumpsKeywordStage obs (pyDumpsInitDefault obs) (pyDumpsInitOption obs) with
        | .error e => .reject e
        | .ok (defaultObj, optionObj) =>
            if obs.nargs = 0 then
              .reject .missingObj
            else
              match obs.optionResult optionObj with
              | none => .reject .optionFailure
              | some opts =>
                  pyDumpsTail obs opts (pyDumpsDefaultCallable obs defaultObj)
                    obs.bytesSinkReady) := rfl

theorem pyDumps_source_arity_rejected (obs : PyDumpsObs)
    (h : obs.nargs > 3) :
    pyDumpsSource obs = .reject (.arity obs.nargs) := by
  simp [pyDumpsSource, h]

theorem pyDumps_source_tuple_failure (obs : PyDumpsObs)
    (hle : obs.nargs ≤ 3) (hkw : obs.kwPresent = true)
    (hcount : obs.kwCount = none) :
    pyDumpsSource obs = .reject .tupleSize := by
  have hgt : ¬ obs.nargs > 3 := by omega
  have hstage : pyDumpsKeywordStage obs (pyDumpsInitDefault obs)
      (pyDumpsInitOption obs) = .error .tupleSize := by
    simp [pyDumpsKeywordStage, hkw, hcount]
  simp [pyDumpsSource, hgt, hstage]

private theorem pyDumps_source_kw_error (obs : PyDumpsObs) (e : EntryReject)
    (hle : obs.nargs ≤ 3) (hstage : pyDumpsKeywordStage obs
      (pyDumpsInitDefault obs) (pyDumpsInitOption obs) = .error e) :
    pyDumpsSource obs = .reject e := by
  have hgt : ¬ obs.nargs > 3 := by omega
  simp [pyDumpsSource, hgt, hstage]

theorem pyDumps_source_kw_item_failure (obs : PyDumpsObs) (c : Nat)
    (hle : obs.nargs ≤ 3) (hkw : obs.kwPresent = true)
    (hcount : obs.kwCount = some c)
    (hloop : kwLoop obs (pyDumpsInitDefault obs) (pyDumpsInitOption obs)
      (List.range c) = .error .kwItem) :
    pyDumpsSource obs = .reject .kwItem := by
  apply pyDumps_source_kw_error obs .kwItem hle
  simp [pyDumpsKeywordStage, hkw, hcount, hloop]

theorem pyDumps_source_kw_span_failure (obs : PyDumpsObs) (c : Nat)
    (hle : obs.nargs ≤ 3) (hkw : obs.kwPresent = true)
    (hcount : obs.kwCount = some c)
    (hloop : kwLoop obs (pyDumpsInitDefault obs) (pyDumpsInitOption obs)
      (List.range c) = .error .kwSpan) :
    pyDumpsSource obs = .reject .kwSpan := by
  apply pyDumps_source_kw_error obs .kwSpan hle
  simp [pyDumpsKeywordStage, hkw, hcount, hloop]

theorem pyDumps_source_duplicate_default (obs : PyDumpsObs) (c : Nat)
    (hle : obs.nargs ≤ 3) (hkw : obs.kwPresent = true)
    (hcount : obs.kwCount = some c)
    (hloop : kwLoop obs (pyDumpsInitDefault obs) (pyDumpsInitOption obs)
      (List.range c) = .error .duplicateDefault) :
    pyDumpsSource obs = .reject .duplicateDefault := by
  apply pyDumps_source_kw_error obs .duplicateDefault hle
  simp [pyDumpsKeywordStage, hkw, hcount, hloop]

theorem pyDumps_source_duplicate_option (obs : PyDumpsObs) (c : Nat)
    (hle : obs.nargs ≤ 3) (hkw : obs.kwPresent = true)
    (hcount : obs.kwCount = some c)
    (hloop : kwLoop obs (pyDumpsInitDefault obs) (pyDumpsInitOption obs)
      (List.range c) = .error .duplicateOption) :
    pyDumpsSource obs = .reject .duplicateOption := by
  apply pyDumps_source_kw_error obs .duplicateOption hle
  simp [pyDumpsKeywordStage, hkw, hcount, hloop]

theorem pyDumps_source_unexpected_kw (obs : PyDumpsObs) (c : Nat)
    (hle : obs.nargs ≤ 3) (hkw : obs.kwPresent = true)
    (hcount : obs.kwCount = some c) (bytes : List UInt8)
    (hloop : kwLoop obs (pyDumpsInitDefault obs) (pyDumpsInitOption obs)
      (List.range c) = .error (.unexpectedKw bytes)) :
    pyDumpsSource obs = .reject (.unexpectedKw bytes) := by
  apply pyDumps_source_kw_error obs (.unexpectedKw bytes) hle
  simp [pyDumpsKeywordStage, hkw, hcount, hloop]

theorem pyDumps_source_missing_obj (obs : PyDumpsObs)
    (hle : obs.nargs ≤ 3) (d o : Option Nat)
    (hkw : pyDumpsKeywordStage obs (pyDumpsInitDefault obs)
      (pyDumpsInitOption obs) = .ok (d, o))
    (hzero : obs.nargs = 0) :
    pyDumpsSource obs = .reject .missingObj := by
  have hgt : ¬ obs.nargs > 3 := by omega
  simp [pyDumpsSource, hgt, hkw, hzero]

theorem pyDumps_source_option_failure (obs : PyDumpsObs)
    (hle : obs.nargs ≤ 3) (d o : Option Nat)
    (hkw : pyDumpsKeywordStage obs (pyDumpsInitDefault obs)
      (pyDumpsInitOption obs) = .ok (d, o))
    (hnz : obs.nargs ≠ 0)
    (hopt : obs.optionResult o = none) :
    pyDumpsSource obs = .reject .optionFailure := by
  have hgt : ¬ obs.nargs > 3 := by omega
  simp [pyDumpsSource, hgt, hkw, hnz, hopt]

theorem pyDumps_source_option_refines (bits : Nat) :
    (SourceOptions.fromBits bits).toModel =
      Zjson.Python.Dumps.Options.ofBits bits :=
  sourceOptions_fromBits_refines bits

theorem pyDumps_source_default_capability (obs : PyDumpsObs) :
    (∀ d : Nat, pyDumpsDefaultCallable obs (some d) =
      if obs.callable (some d) then some d else none) ∧
    pyDumpsDefaultCallable obs none = none := by
  constructor
  · intro d; rfl
  · rfl

theorem pyDumpsEncodeError_spec (err : SourceError) :
    pyDumpsEncodeError err =
      (match err with
       | .needsSnapshot => .needsSnapshotError
       | .pyFailure => .pyFailure
       | _ => .encodeRefusal err) := by
  cases err <;> rfl

theorem pyDumps_source_after_option (obs : PyDumpsObs) (d o : Option Nat)
    (opts : SourceOptions)
    (hle : obs.nargs ≤ 3)
    (hkw : pyDumpsKeywordStage obs (pyDumpsInitDefault obs)
      (pyDumpsInitOption obs) = .ok (d, o))
    (hnz : obs.nargs ≠ 0)
    (hopt : obs.optionResult o = some opts) :
    pyDumpsSource obs =
      pyDumpsTail obs opts (pyDumpsDefaultCallable obs d) obs.bytesSinkReady := by
  have hgt : ¬ obs.nargs > 3 := by omega
  simp [pyDumpsSource, hgt, hkw, hnz, hopt]

theorem pyDumps_source_encode_error_map (obs : PyDumpsObs) (d o : Option Nat)
    (opts : SourceOptions)
    (hle : obs.nargs ≤ 3)
    (hkw : pyDumpsKeywordStage obs (pyDumpsInitDefault obs)
      (pyDumpsInitOption obs) = .ok (d, o))
    (hnz : obs.nargs ≠ 0)
    (hopt : obs.optionResult o = some opts)
    (err : SourceError) (henc : obs.encode = .error err) :
    pyDumpsSource obs = .reject (pyDumpsEncodeError err) := by
  rw [pyDumps_source_after_option obs d o opts hle hkw hnz hopt]
  simp [pyDumpsTail, henc]

theorem pyDumps_source_newline_and_sink (obs : PyDumpsObs) (opts : SourceOptions)
    (dc : Option Nat) (ownerPresent : Bool) (henc : obs.encode = .ok ()) :
    (opts.appendNewline = true → ∀ err : SourceError,
        obs.appendNewline = .error err →
        pyDumpsTail obs opts dc ownerPresent = .reject .newlineFailure) ∧
      (opts.appendNewline = false → obs.sinkObjPresent = false →
        pyDumpsTail obs opts dc ownerPresent =
          .inlineReturn opts dc ownerPresent false obs.bufferTextLen) ∧
      (opts.appendNewline = true → obs.appendNewline = .ok () →
        obs.sinkObjPresent = false →
        pyDumpsTail obs opts dc ownerPresent =
          .inlineReturn opts dc ownerPresent true obs.bufferTextLen) ∧
      (opts.appendNewline = false → obs.sinkObjPresent = true →
        obs.sinkFinishOk = false →
        pyDumpsTail obs opts dc ownerPresent = .reject .sinkFinishFailure) ∧
      (opts.appendNewline = false → obs.sinkObjPresent = true →
        obs.sinkFinishOk = true →
        pyDumpsTail obs opts dc ownerPresent =
          .sinkReturn opts dc ownerPresent false obs.sinkTake) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hn err herr; simp [pyDumpsTail, henc, hn, herr]
  · intro hn hobj; simp [pyDumpsTail, henc, hn, hobj]
  · intro hn hnl hobj; simp [pyDumpsTail, henc, hn, hnl, hobj]
  · intro hn hobj hfin; simp [pyDumpsTail, henc, hn, hobj, hfin]
  · intro hn hobj hfin; simp [pyDumpsTail, henc, hn, hobj, hfin]

/-! ## Concrete entry witnesses -/

def witnessOptions : SourceOptions :=
  { indent2 := false, nonStrKeys := false, sortKeys := false,
    strictInteger := false, appendNewline := false }

def witnessOptionsNewline : SourceOptions :=
  { indent2 := false, nonStrKeys := false, sortKeys := false,
    strictInteger := false, appendNewline := true }

def baseDumpsObs : PyDumpsObs :=
  { nargs := 1
    arg := fun _ => 0
    kwPresent := false
    kwCount := none
    kwItem := fun _ => .itemMissing
    optionResult := fun _ => some witnessOptions
    callable := fun _ => false
    encode := .ok ()
    appendNewline := .ok ()
    bytesSinkReady := false
    sinkObjPresent := false
    sinkFinishOk := true
    sinkTake := none
    bufferTextLen := 7 }

theorem witness_pyDumps_entry_decisions :
    pyDumpsSource
        { baseDumpsObs with
          nargs := 4 } = .reject (.arity 4) ∧
      pyDumpsSource
        { baseDumpsObs with
          nargs := 0 } = .reject .missingObj ∧
      pyDumpsSource
        { baseDumpsObs with
          nargs := 2
          kwPresent := true
          kwCount := some 1
          kwItem := fun i => if i = 0 then .span defaultKwBytes
            else .itemMissing } = .reject .duplicateDefault ∧
      pyDumpsSource
        { baseDumpsObs with
          nargs := 1
          kwPresent := true
          kwCount := some 1
          kwItem := fun i => if i = 0 then .span [0x78]
            else .itemMissing } = .reject (.unexpectedKw [0x78]) ∧
      pyDumpsSource baseDumpsObs =
        .inlineReturn witnessOptions none false false 7 ∧
      pyDumpsSource
        { baseDumpsObs with
          nargs := 2
          arg := fun i => if i = 1 then 5 else 0
          callable := fun o => o = some 5 } =
        .inlineReturn witnessOptions (some 5) false false 7 ∧
      pyDumpsSource
        { baseDumpsObs with
          optionResult := fun _ => none } = .reject .optionFailure ∧
      pyDumpsSource
        { baseDumpsObs with
          optionResult := fun _ => some witnessOptionsNewline
          appendNewline := .error .noMemory } = .reject .newlineFailure ∧
      pyDumpsSource
        { baseDumpsObs with
          sinkObjPresent := true
          sinkFinishOk := false } = .reject .sinkFinishFailure ∧
      pyDumpsSource
        { baseDumpsObs with
          sinkObjPresent := true
          sinkFinishOk := true
          sinkTake := some 9 } =
        .sinkReturn witnessOptions none false false (some 9) := by
  decide

/-! ## Six CPython call-boundary closures -/

theorem encodeIntSlow_boundary_closed :
    encodeIntSlowSha256.length = 64 ∧
      ∀ calls : EncodeIntSlowCalls,
        (match calls.strResult with
         | none => encodeIntSlowSource calls = .pyFailure none
         | some ref =>
             match calls.utf8Result with
             | none => encodeIntSlowSource calls = .pyFailure (some ref)
             | some (_, len) =>
                 if len < 0 then
                   encodeIntSlowSource calls = .pyFailure (some ref)
                 else
                   encodeIntSlowSource calls = .intDecimal ref len.toNat) := by
  refine ⟨by decide, ?_⟩
  intro calls
  exact encodeIntSlow_source_denotation calls

theorem raiseEncodeError_boundary_closed (tag : EncodeErrorTag)
    (offenderName : String) :
    raiseEncodeErrorSha256.length = 64 ∧
      (raiseEncodeErrorPlan tag).excClass =
        (tag.toDumpsError offenderName).exceptionClass ∧
      (raiseEncodeErrorPlan tag).messageBytes offenderName =
        (tag.toDumpsError offenderName).message := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [raiseEncodeErrorPlan_class_refines (tag := tag)]
    cases tag <;>
      simp [EncodeErrorTag.toDumpsError, DumpsError.exceptionClass]
  · exact raiseEncodeErrorPlan_message_refines tag offenderName

theorem unicodeSpanUncached_boundary_closed :
    unicodeSpanUncachedSha256.length = 64 ∧
      ∀ utf8 : Utf8Outcome,
        (match utf8 with
         | .null => unicodeSpanUncachedSource utf8 = none
         | .ptrLen ptr len =>
             if len < 0 then unicodeSpanUncachedSource utf8 = none
             else unicodeSpanUncachedSource utf8 = some (ptr, len.toNat)) := by
  exact ⟨by decide, unicodeSpanUncached_source_denotation⟩

theorem optionFromObject_boundary_closed :
    optionFromObjectSha256.length = 64 ∧
      ∀ r : OptionRead,
        (match r.arg? with
         | none => optionFromObjectTrace r = .error .pyFailure
         | some a =>
             match optionFromObjectSource a with
             | .ok o => optionFromObjectTrace r = .ok o
             | .error _ =>
                 optionFromObjectTrace r = .error (.unsupportedType "Invalid opts")) ∧
        (match r.arg? with
         | none => optionFromObjectTrace r = .error .pyFailure
         | some a =>
             match optionFromObjectTrace r with
             | .ok o => optionFromObjectModel a = .ok o.toModel
             | .error e =>
                 e = .unsupportedType "Invalid opts" ∧
                   optionFromObjectModel a =
                     .error (.unsupportedType "Invalid opts")) := by
  refine ⟨by decide, ?_⟩
  intro r
  exact ⟨optionFromObjectTrace_arg? r, optionFromObjectTrace_source_refines r⟩

theorem snapshotRefs_boundary_closed :
    snapshotRefsSha256.length = 64 ∧
      ∀ (h : Heap) (items : List ObjId) (mallocOk : Bool),
        (match snapshotRefsSource h items mallocOk with
         | .ok (snap, h') =>
             (items = [] ∧ snap.items = none ∧ snap.count = 0 ∧ h' = h) ∨
               (items ≠ [] ∧ snap.items = some items ∧
                 snap.count = items.length ∧ h' = h.retainAll items)
         | .error err => err = .noMemory) := by
  exact ⟨by decide, snapshotRefs_source_denotation⟩

theorem releaseRefs_boundary_closed :
    releaseRefsSha256.length = 64 ∧
      ∀ (h : Heap) (items : List ObjId) (x : ObjId),
        (releaseRefsSource (h.retainAll items)
            { items := some items, count := items.length }).lookup x =
          h.lookup x ∧
        releaseRefsSource h { items := none, count := 0 } = h := by
  exact ⟨by decide, releaseRefs_source_denotation⟩

theorem witness_adapterEntry_boundary_closed :
    encodeIntSlowSource ⟨some 9, some (100, 3)⟩ = .intDecimal 9 3 ∧
      (raiseEncodeErrorPlan .nonFiniteFloat).excClass = .valueError ∧
      (raiseEncodeErrorPlan .unsupportedType).messageBytes "int" =
        String.toUTF8 ("Object of type " ++ "int" ++
          " is not JSON serializable") ∧
      unicodeSpanUncachedSource (.ptrLen 100 6) = some (100, 6) ∧
      optionFromObjectTrace
          { present := true, isNone := false, exactLong := true,
            fastPath := true, tag := 0, firstDigit := 65,
            errorOccurred := false, overflow := 0, value := 65 } =
        .ok (SourceOptions.fromBits 65) ∧
      snapshotRefsSource [] [] true =
        .ok ({ items := none, count := 0 }, []) ∧
      releaseRefsSource [] { items := none, count := 0 } = [] := by
  refine ⟨by decide, by decide, by simp [raiseEncodeErrorPlan, RaisePlan.messageBytes], by decide, ?_, ?_, rfl⟩
  · simp [optionFromObjectTrace, OptionRead.arg?]
  · rfl

#print axioms typeName_pin_shape
#print axioms typeName_source_denotation
#print axioms typeName_missing_object
#print axioms typeName_missing_type_object
#print axioms typeName_present
#print axioms witness_typeName_source
#print axioms pyDumps_pin_shape
#print axioms pyDumps_source_denotation
#print axioms pyDumps_source_arity_rejected
#print axioms pyDumps_source_tuple_failure
#print axioms pyDumps_source_kw_item_failure
#print axioms pyDumps_source_kw_span_failure
#print axioms pyDumps_source_duplicate_default
#print axioms pyDumps_source_duplicate_option
#print axioms pyDumps_source_unexpected_kw
#print axioms pyDumps_source_missing_obj
#print axioms pyDumps_source_option_failure
#print axioms pyDumps_source_option_refines
#print axioms pyDumps_source_default_capability
#print axioms pyDumpsEncodeError_spec
#print axioms pyDumps_source_encode_error_map
#print axioms pyDumps_source_newline_and_sink
#print axioms witness_pyDumps_entry_decisions
#print axioms encodeIntSlow_boundary_closed
#print axioms raiseEncodeError_boundary_closed
#print axioms unicodeSpanUncached_boundary_closed
#print axioms optionFromObject_boundary_closed
#print axioms snapshotRefs_boundary_closed
#print axioms releaseRefs_boundary_closed
#print axioms witness_adapterEntry_boundary_closed

end Zjson.CPython
