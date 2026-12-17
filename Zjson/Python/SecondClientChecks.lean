/-
The checks for the second client.  `#eval` verifies that every anchor of
`dictBody` occurs verbatim in the `_zigolean_dict` source; that is a textual
preflight for the by-inspection source relation, not a semantics of Zig.  The
blob and sha256 are checked out of band (`git hash-object`, `sha256sum`)
because this check reads the working file.  `#print axioms` is the axiom census:
the repository allows `propext`, `Classical.choice` and `Quot.sound`, and no
`sorryAx`.
-/
import Zjson.Python.SecondClient

open Zjson.Python

/-- The pinned dict extension and the source expressions the client model
stands for.  `blob` and `sha256` pin the source revision the anchors were taken
from; the build checks the anchors only. -/
structure DictBody where
  path : String
  blob : String
  sha256 : String
  anchors : List String
deriving Repr

def dictBody : DictBody :=
  { path := "python/src/zigolean_dict_ext.zig"
    blob := "73b339652fd8d815270b9394f5b1c90e31b9b307"
    sha256 := "eeb0882899b0bc47f071fbf73489b1a8f480c5ec693f5b6e60bd4222c4cefdc3"
    anchors :=
      [ "const dict = PyDict_New() orelse return null;"
      , "if (keys.?.ob_type != tuple_type or values.?.ob_type != tuple_type) {"
      , "if (inject < -2) {"
      , "if (inject == -2) {"
      , "if (inject == i) {"
      , "_ = PyErr_NoMemory();"
      , "if (PyTuple_Size(keys) != PyTuple_Size(values))"
      , "const keyMaybe = PyTuple_GetItem(keys, i);"
      , "const valMaybe = PyTuple_GetItem(values, i);"
      , "if (keyMaybe == null or valMaybe == null) {"
      , "Py_IncRef(key);"
      , "Py_IncRef(val);"
      , "if (PyDict_SetItem(dict, key, val) != 0)"
      , "Py_DecRef(key);"
      , "Py_DecRef(val);"
      , "Py_DecRef(dict);"
      , "PyErr_Fetch(&exc_type, &exc_value, &exc_traceback);"
      , "PyErr_Restore(exc_type, exc_value, exc_traceback);"
      , "PyExc_TypeError"
      , "return dict;"
      , "PyModule_Create2(&module_def, PYTHON_API_VERSION)"
      ] }

/-- Every nonempty anchor occurs at least once. -/
def anchorsPresent (source : String) : Bool :=
  dictBody.anchors.all (fun (a : String) => a.length > 0 && (source.splitOn a).length > 1)

#eval do
  let source ← IO.FS.readFile dictBody.path
  if anchorsPresent source then
    IO.println s!"Second-client dict anchors: all {dictBody.anchors.length} occur in {dictBody.path}"
  else
    let missing := dictBody.anchors.filter
      (fun (a : String) => a.length == 0 || (source.splitOn a).length == 1)
    throw (IO.userError s!"Second-client dict anchors missing: {missing}")

#print axioms DictBody
#print axioms dictBody
#print axioms anchorsPresent
#print axioms Pair
#print axioms acquire
#print axioms AcquirePre
#print axioms PairsAvoid
#print axioms Builds
#print axioms Heap.preserves_trans
#print axioms Heap.lookup_append_self
#print axioms dictAt_append_self
#print axioms CallerFrame.framed_trans
#print axioms acquire_framed
#print axioms acquire_dict_set_pre
#print axioms dict_set_step_success
#print axioms builds_success_aux
#print axioms builds_success
#print axioms build_success
#print axioms alloc_failure_document
#print axioms dict_set_failure_document
#print axioms injection_failure
#print axioms Control.keysOf
#print axioms Control.keyMem
#print axioms Control.keyMem_true_iff
#print axioms Control.contains_true_iff
#print axioms Control.firstKeyOrder
#print axioms Control.lastValue
#print axioms Control.lookupKey
#print axioms Control.insert_entries_new
#print axioms Control.insert_entries_dup
#print axioms Control.keysOf_insert
#print axioms Control.insert_contains_iff
#print axioms Control.find?_entries_insert_dup
#print axioms Control.keys_foldl
#print axioms Control.foldl_entries_keys
#print axioms Control.lookupKey_insert_self
#print axioms Control.lookupKey_insert_ne
#print axioms Control.lookupKey_insert
#print axioms Control.lookupKey_foldl
#print axioms Control.foldl_entries_lookup
