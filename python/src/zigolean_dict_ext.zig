// zigolean_dict_ext.zig -- `_zigolean_dict`, the CPython extension.
//
// One call folds a pair of equal-length tuples into a Python dict, copying
// each key and value exactly as `dict(zip(keys, values))` would.  The C API
// is declared here rather than imported so the build needs no Python
// headers; the declarations are the version-specific public ABI for CPython
// 3.12 on x86-64 Linux.
//
// The optional `inject_at` argument makes the allocation path observable: a
// negative sentinel asks for an out-of-memory report before the dict exists,
// a non-negative index asks for one after the first `inject_at` pairs have
// been inserted.  Either way the partially built dict is released without
// disturbing the exception being raised.

// ---------------------------------------------------------------------------
// CPython 3.12 public C API (version-specific, no Py_LIMITED_API).
// ---------------------------------------------------------------------------

const PyObject = extern struct {
    ob_refcnt: isize,
    ob_type: ?*anyopaque,
};

// A `METH_KEYWORDS` method has this three-argument shape.  CPython's
// `PyMethodDef.ml_meth` field is the raw function pointer and the loader casts
// it according to `ml_flags`, so the extra `kwargs` parameter is ABI-compatible
// with the two-argument `PyCFunction` P1 declares for positional-only methods.
const PyCFunction = *const fn (?*PyObject, ?*PyObject, ?*PyObject) callconv(.c) ?*PyObject;

const PyMethodDef = extern struct {
    ml_name: ?[*:0]const u8,
    ml_meth: ?PyCFunction,
    ml_flags: c_int,
    ml_doc: ?[*:0]const u8,
};

const PyModuleDef_Base = extern struct {
    ob_base: PyObject,
    m_init: ?*anyopaque,
    m_index: isize,
    m_copy: ?*PyObject,
};

const PyModuleDef = extern struct {
    m_base: PyModuleDef_Base,
    m_name: ?[*:0]const u8,
    m_doc: ?[*:0]const u8,
    m_size: isize,
    m_methods: ?[*]PyMethodDef,
    m_slots: ?*anyopaque,
    m_traverse: ?*anyopaque,
    m_clear: ?*anyopaque,
    m_free: ?*anyopaque,
};

const METH_VARARGS: c_int = 0x0001;
const METH_KEYWORDS: c_int = 0x0002;
const PYTHON_API_VERSION: c_int = 1013;

extern fn PyArg_ParseTupleAndKeywords(args: ?*PyObject, kwargs: ?*PyObject, format: [*:0]const u8, kwlist: [*]const ?[*:0]const u8, ...) c_int;
extern fn PyTuple_Size(o: ?*PyObject) isize;
extern fn PyTuple_GetItem(o: ?*PyObject, i: isize) ?*PyObject;
extern fn PyDict_New() ?*PyObject;
extern fn PyDict_SetItem(d: ?*PyObject, k: ?*PyObject, v: ?*PyObject) c_int;
extern fn Py_IncRef(o: ?*PyObject) void;
extern fn Py_DecRef(o: ?*PyObject) void;
extern fn PyErr_NoMemory() ?*PyObject;
extern fn PyErr_SetString(t: ?*PyObject, msg: [*:0]const u8) void;
extern fn PyErr_Fetch(t: *?*PyObject, v: *?*PyObject, tb: *?*PyObject) void;
extern fn PyErr_Restore(t: ?*PyObject, v: ?*PyObject, tb: ?*PyObject) void;
extern fn PyModule_Create2(def: ?*PyModuleDef, apiver: c_int) ?*PyObject;
extern var PyExc_TypeError: ?*PyObject;
extern var PyExc_ValueError: ?*PyObject;
extern var PyTuple_Type: anyopaque;

// ---------------------------------------------------------------------------
// Cleanup.  Deallocating a container may run arbitrary Python code, so the
// active exception is detached before the decrefs and restored afterwards;
// otherwise a `__del__` or weakref callback could clear the error indicator.
// ---------------------------------------------------------------------------

fn unwindPair(dict: ?*PyObject, key: ?*PyObject, val: ?*PyObject) void {
    var exc_type: ?*PyObject = null;
    var exc_value: ?*PyObject = null;
    var exc_traceback: ?*PyObject = null;
    PyErr_Fetch(&exc_type, &exc_value, &exc_traceback);
    Py_DecRef(key);
    Py_DecRef(val);
    Py_DecRef(dict);
    PyErr_Restore(exc_type, exc_value, exc_traceback);
}

fn unwindDict(dict: ?*PyObject) void {
    var exc_type: ?*PyObject = null;
    var exc_value: ?*PyObject = null;
    var exc_traceback: ?*PyObject = null;
    PyErr_Fetch(&exc_type, &exc_value, &exc_traceback);
    Py_DecRef(dict);
    PyErr_Restore(exc_type, exc_value, exc_traceback);
}

// ---------------------------------------------------------------------------
// build(keys, values, /, inject_at=-1)
// ---------------------------------------------------------------------------

// Empty names keep `keys` and `values` positional-only, as the signature
// `build(keys, values, /, inject_at=-1)` says; only `inject_at` has a keyword.
var build_kwlist = [_]?[*:0]const u8{ "", "", "inject_at", null };

fn pyBuild(_: ?*PyObject, args: ?*PyObject, kwargs: ?*PyObject) callconv(.c) ?*PyObject {
    var keys: ?*PyObject = null;
    var values: ?*PyObject = null;
    var inject: isize = -1;
    if (PyArg_ParseTupleAndKeywords(args, kwargs, "OO|n", &build_kwlist, &keys, &values, &inject) == 0) return null;

    const tuple_type: ?*anyopaque = @ptrCast(&PyTuple_Type);
    if (keys.?.ob_type != tuple_type or values.?.ob_type != tuple_type) {
        PyErr_SetString(PyExc_TypeError, "build() keys and values must be tuples");
        return null;
    }
    if (inject < -2) {
        PyErr_SetString(PyExc_ValueError, "inject_at must be -2, -1, or an index");
        return null;
    }
    if (PyTuple_Size(keys) != PyTuple_Size(values)) {
        PyErr_SetString(PyExc_ValueError, "build() keys and values must have the same length");
        return null;
    }
    if (inject == -2) {
        _ = PyErr_NoMemory();
        return null;
    }

    const dict = PyDict_New() orelse return null;
    const len = PyTuple_Size(keys);
    var i: isize = 0;
    while (i < len) : (i += 1) {
        const keyMaybe = PyTuple_GetItem(keys, i);
        const valMaybe = PyTuple_GetItem(values, i);
        if (keyMaybe == null or valMaybe == null) {
            unwindDict(dict);
            return null;
        }
        // Borrowed references; the invocation owns one each after the increfs.
        const key = keyMaybe.?;
        const val = valMaybe.?;
        Py_IncRef(key);
        Py_IncRef(val);
        if (inject == i) {
            _ = PyErr_NoMemory();
            unwindPair(dict, key, val);
            return null;
        }
        if (PyDict_SetItem(dict, key, val) != 0) {
            // SetItem retains neither on failure; the pair is still owned here.
            unwindPair(dict, key, val);
            return null;
        }
        Py_DecRef(key);
        Py_DecRef(val);
    }
    // One owned reference transfers to the caller.
    return dict;
}

var methods = [_]PyMethodDef{
    .{
        .ml_name = "build",
        .ml_meth = @ptrCast(&pyBuild),
        .ml_flags = METH_VARARGS | METH_KEYWORDS,
        .ml_doc = "build(keys, values, /, inject_at=-1) -> dict\n\nBuild a dict from two equal-length tuples.",
    },
    .{ .ml_name = null, .ml_meth = null, .ml_flags = 0, .ml_doc = null },
};

var module_def = PyModuleDef{
    .m_base = .{
        .ob_base = .{ .ob_refcnt = 1, .ob_type = null },
        .m_init = null,
        .m_index = 0,
        .m_copy = null,
    },
    .m_name = "_zigolean_dict",
    .m_doc = "Dict construction from tuple pairs with an allocation-injection hook.",
    .m_size = -1,
    .m_methods = &methods,
    .m_slots = null,
    .m_traverse = null,
    .m_clear = null,
    .m_free = null,
};

export fn PyInit__zigolean_dict() ?*PyObject {
    return PyModule_Create2(&module_def, PYTHON_API_VERSION);
}
