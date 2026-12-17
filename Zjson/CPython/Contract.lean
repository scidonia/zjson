/-
The call-shape vocabulary, the call-contract record shape, and the C1 census of
the CPython surface the five Zig translation units declare.

This module declares call *shapes* and the surface inventory; it states no law.
`CallContract`'s `pre`, `postOk` and `postErr` are left unfilled — C3 owns the
per-API contracts and the semantic table.  `usedSymbols` is the 56-name
function census; `usedSurface` is the C1-relevant shape subset, not the full
semantic table.

A parameter mode is one of the three reference modes — borrowed (not consumed),
owned (the invocation keeps its reference), stolen (the callee consumes the
caller's reference in every outcome) — or `scalar`, a non-object C argument.
The borrow/steal rules apply only to the reference modes.
-/
import Zjson.CPython.Heap

set_option autoImplicit false

namespace Zjson.CPython

/-- How a callee treats a parameter reference. -/
inductive RefMode where
  | borrowed
  | owned
  | stolen
  | scalar
deriving DecidableEq, Repr

/-- How a callee returns a reference (or a scalar). -/
inductive ReturnMode where
  | void
  | newRef
  | borrowed
  | scalar
deriving DecidableEq, Repr

/-- One parameter: name, mode, and whether `NULL` is allowed. -/
structure ParamShape where
  name : String
  mode : RefMode
  nullable : Bool := false
deriving Repr, DecidableEq

/-- The shape of one C-API call: parameters, return mode and the four flags
the inventory's tables distinguish. -/
structure ApiShape where
  name : String
  params : List ParamShape
  returns : ReturnMode
  mayRaise : Bool := true
  stealsOnError : Bool := false
  runsPython : Bool := false
  isPrivate : Bool := false
  isWeak : Bool := false
deriving Repr, DecidableEq

/-- Weak well-formedness: only internally contradictory shapes are rejected. -/
@[reducible] def ApiShape.WellFormed (a : ApiShape) : Prop :=
  a.name ≠ "" ∧
  (a.stealsOnError = true → a.mayRaise = true) ∧
  (a.isWeak = true → a.isPrivate = true) ∧
  (a.returns = .newRef → a.mayRaise = true)

/-- A call outcome: no object, an object reference, or a scalar. -/
inductive CallResult where
  | none
  | ref (o : ObjId)
  | scalar (v : Int)
deriving Repr

/-- The shape C3 fills.  C1 states no instance and no law. -/
structure CallContract where
  shape : ApiShape
  pre : Invocation → Prop
  postOk : Invocation → CallResult → Invocation → Prop
  postErr : Invocation → PyErr → Invocation → Prop

/-- A parameter shape with `NULL` not allowed. -/
def param (name : String) (mode : RefMode) : ParamShape := ⟨name, mode, false⟩

/-- The 56 CPython function names the five Zig translation units declare. -/
def usedSymbols : List String :=
  [ "PyUnicode_New", "_PyDict_NewPresized", "_PyDict_SetItem_KnownHash",
    "PyObject_Hash", "PyUnicode_FromStringAndSize", "PyList_New", "PyDict_New",
    "PyLong_FromLongLong", "PyLong_FromUnsignedLongLong", "PyLong_FromString",
    "PyFloat_FromDouble", "PyOS_string_to_double", "PyErr_Occurred", "PyErr_Clear",
    "Py_IncRef", "Py_DecRef",
    "PyArg_ParseTuple", "PyBytes_AsString", "PyBytes_AsStringAndSize", "PyBytes_Size",
    "PyByteArray_AsString", "PyByteArray_Size", "PyUnicode_AsUTF8AndSize",
    "PyObject_GetBuffer", "PyBuffer_Release", "PyType_IsSubtype",
    "PyErr_ExceptionMatches", "PyBytes_FromStringAndSize", "_PyBytes_Resize",
    "PyList_Append", "PyDict_SetItem", "PyUnicode_DecodeUTF8", "PyErr_NewException",
    "PyErr_SetString", "PyErr_NoMemory", "PyErr_Format", "PyTuple_Size",
    "PyTuple_GetItem", "PyObject_Str", "PyLong_AsLongLongAndOverflow", "PyDict_Next",
    "PyDict_Copy", "PyModule_Create2", "PyModule_AddObjectRef", "PyCallable_Check",
    "PyCapsule_Import", "PyImport_ImportModule", "PyType_GetDict",
    "PyDict_GetItemString", "PyObject_GetAttr", "PyObject_GetAttrString",
    "PyObject_CallMethod", "PyObject_Vectorcall",
    "PyArg_ParseTupleAndKeywords", "PyErr_Fetch", "PyErr_Restore" ]

/-- The C1-relevant call shapes: constructors, mutators, readers, refcount,
error, type and buffer entry points.  C3 owns the remaining symbols and the
semantics. -/
def usedSurface : List ApiShape :=
  [ { name := "PyUnicode_New", params := [param "size" .scalar, param "maxchar" .scalar], returns := .newRef },
    { name := "PyUnicode_FromStringAndSize", params := [param "s" .scalar, param "n" .scalar], returns := .newRef },
    { name := "PyList_New", params := [param "n" .scalar], returns := .newRef },
    { name := "PyDict_New", params := [], returns := .newRef },
    { name := "PyLong_FromString", params := [param "s" .scalar, param "pend" .scalar, param "base" .scalar], returns := .newRef },
    { name := "PyLong_FromLongLong", params := [param "v" .scalar], returns := .newRef },
    { name := "PyFloat_FromDouble", params := [param "d" .scalar], returns := .newRef },
    { name := "PyBytes_FromStringAndSize", params := [param "s" .scalar, param "n" .scalar], returns := .newRef },
    { name := "PyList_Append", params := [param "l" .borrowed, param "item" .borrowed], returns := .scalar },
    { name := "PyDict_SetItem", params := [param "d" .borrowed, param "k" .borrowed, param "v" .borrowed], returns := .scalar },
    { name := "_PyDict_SetItem_KnownHash", params := [param "d" .borrowed, param "k" .borrowed, param "v" .borrowed, param "hash" .scalar], returns := .scalar, isPrivate := true },
    { name := "PyBytes_AsStringAndSize", params := [param "o" .borrowed, param "buf" .scalar, param "len" .scalar], returns := .scalar },
    { name := "PyUnicode_AsUTF8AndSize", params := [param "o" .borrowed, param "len" .scalar], returns := .borrowed },
    { name := "PyTuple_GetItem", params := [param "o" .borrowed, param "i" .scalar], returns := .borrowed },
    { name := "PyDict_Next", params := [param "d" .borrowed, param "pos" .scalar, param "key" .scalar, param "value" .scalar], returns := .scalar },
    { name := "PyObject_Str", params := [param "o" .borrowed], returns := .newRef, runsPython := true },
    { name := "Py_IncRef", params := [param "o" .borrowed], returns := .void, mayRaise := false },
    { name := "Py_DecRef", params := [param "o" .stolen], returns := .void, mayRaise := false, runsPython := true },
    { name := "PyErr_Occurred", params := [], returns := .borrowed, mayRaise := false },
    { name := "PyErr_Clear", params := [], returns := .void, mayRaise := false },
    { name := "PyErr_SetString", params := [param "t" .borrowed, param "msg" .scalar], returns := .void },
    { name := "PyErr_NoMemory", params := [], returns := .newRef },
    { name := "PyType_IsSubtype", params := [param "a" .borrowed, param "b" .borrowed], returns := .scalar, mayRaise := false },
    { name := "PyObject_GetBuffer", params := [param "o" .borrowed, param "view" .scalar, param "flags" .scalar], returns := .scalar },
    { name := "PyBuffer_Release", params := [param "view" .scalar], returns := .void, mayRaise := false, runsPython := true },
    { name := "_PyBytes_Resize", params := [param "pv" .stolen, param "newsize" .scalar], returns := .scalar, isPrivate := true, isWeak := true, stealsOnError := true } ]

end Zjson.CPython
