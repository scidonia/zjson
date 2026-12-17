/-
# Ownership state of the Python builder

The CPython binding of the JSON materializer: which references the invocation
holds, which containers are still private, and what an active exception means for
cleanup.  This is an obligation model, not a reference count.  A cached or
immortal object has a count this model never observes; the model records only
whether *this invocation* holds an owned reference, exactly as the P0 ownership
table does.

The model has four parts.

* `PyErr` is the active exception, by class and message.  A step that fails
  leaves one active and a nested step must preserve it while it releases its own
  temporaries.
* `Frame` is one private container under construction.  A list frame names the
  object whose `list` denotation is being grown; an object frame additionally
  carries the pending decoded key whose reference is a temporary until
  `PyDict_SetItem` retains it.
* `State` is the heap denotation, the frame stack, the builder's owned
  temporaries, the active exception and the published root.  Before commit
  `root` is `none`; an invocation never publishes a partial root.
* `CallerFrame` carries the immutable input bytes, which are a lifetime premise
  (the caller keeps them alive for the call), and one sentinel object, which is
  the state-framed resource.  A framing obligation says a step neither consumes
  the sentinel's reference nor changes its denotation.

The CPython API conventions themselves (retain versus steal, which failure leaves
the caller's reference, which failure sets an exception) are frozen as a table
in the P0 record and are assumptions for the target, not definitions here.  The
two signatures that consume a caller reference are kept distinct in the target
module: `ArrayAppendSuccess` releases the child's temporary after a retaining
call, while `ExactListSetSuccess` transfers it outright.

Nothing here is a theorem.
-/
import Zjson.Python.Value

set_option autoImplicit false

namespace Zjson.Python

/-! ### Exceptions -/

/-- The exception classes the materializer can leave active.  `memory` is
CPython's `MemoryError`; `value` covers `PyLong_FromString`'s digit-limit and
number-conversion failures; `type` is the entry's argument check; `runtime` is a
CPython call that failed without one of the named classes. -/
inductive PyErrKind where
  | memory
  | value
  | type
  | runtime
deriving DecidableEq, Repr

/-- An active exception: its class and the message CPython carries. -/
structure PyErr where
  kind : PyErrKind
  message : String
deriving Repr

/-- The canonical `MemoryError`. -/
def PyErr.memory : PyErr := ⟨.memory, "MemoryError"⟩

/-- A `ValueError` with the reference message. -/
def PyErr.value (message : String) : PyErr := ⟨.value, message⟩

/-! ### Object identities and the denotational heap -/

/-- An object identity.  The model does not say how CPython allocates the id;
the builder's fresh-id obligations are relative to `State.heap`. -/
abbrev ObjId := Nat

/-- The current denotation of every live object the invocation can name.  An
object whose entry is absent is not modeled as live here; CPython may still hold
it through an unmodeled reference. -/
abbrev Heap := List (ObjId × PyValue)

/-- The denotation of one object. -/
def Heap.lookup (h : Heap) (o : ObjId) : Option PyValue :=
  (h.find? (fun e => decide (e.1 = o))).map (fun e => e.2)

/-- `h'` is `h` with object `o` re-pointed at `v`; absent objects are left
alone, because a step only updates objects it already names. -/
def Heap.set (h : Heap) (o : ObjId) (v : PyValue) : Heap :=
  h.map (fun e => if e.1 = o then (e.1, v) else e)

/-- A step that does not touch `o`'s denotation. -/
def Heap.preserves (h h' : Heap) (o : ObjId) : Prop :=
  h.lookup o = h'.lookup o

/-- The heap's object identities, for freshness obligations. -/
def Heap.objects (h : Heap) : List ObjId := h.map (fun e => e.1)

/-! ### Frames -/

/-- A private container under construction.  The object id is the container the
step mutates; an object frame's `pendingKey` is the object id of the owned key
temporary whose denotation is a string, until `PyDict_SetItem` retains it. -/
inductive Frame where
  | list (obj : ObjId)
  | object (obj : ObjId) (pendingKey : Option ObjId)
deriving Repr

/-- The container an object frame names. -/
def Frame.obj : Frame → ObjId
  | .list o => o
  | .object o _ => o

/-- A list frame's element sequence, if the frame denotes an array. -/
def Frame.listValue (h : Heap) (f : Frame) : Option (List PyValue) :=
  match f with
  | .list o => (h.lookup o).bind (fun v => match v with | .list xs => some xs | _ => none)
  | .object _ _ => none

/-- An object frame's member list, if the frame denotes an object. -/
def Frame.dictValue (h : Heap) (f : Frame) : Option PyDict :=
  match f with
  | .object o _ => (h.lookup o).bind (fun v => match v with | .dict d => some d | _ => none)
  | .list _ => none

/-! ### Builder and caller state -/

/-- The builder's observable state.  `temps` are object ids of references this
invocation owns exactly once; an id leaves the list when the invocation releases
it, whether it retained the value in a container first or not.  `frames` is a
stack with the innermost frame at the head.  `root` is published only at commit. -/
structure State where
  heap : Heap
  frames : List Frame
  temps : List ObjId
  exc : Option PyErr
  root : Option ObjId
deriving Repr

/-- The resources the caller framed across the call: the immutable input bytes
and one caller-owned sentinel object. -/
structure CallerFrame where
  input : ByteArray
  sentinel : ObjId
deriving Repr

/-- The caller's sentinel is outside this invocation's reference set, and the
framing step leaves its denotation unchanged.  `cf.input` is the framed lifetime
rather than a state predicate: the input is immutable `ByteArray`, the caller
keeps its reference for the call, and the builder's only obligation is not to
retain the borrowed pointer beyond the call. -/
def CallerFrame.framed (cf : CallerFrame) (s s' : State) : Prop :=
  cf.sentinel ∉ s.temps ∧
  cf.sentinel ∉ s'.temps ∧
  s.heap.preserves s'.heap cf.sentinel

/-- A step that keeps the frame stack unchanged. -/
def State.framesUnchanged (s s' : State) : Prop := s'.frames = s.frames

/-- A step that keeps the published root unchanged. -/
def State.rootUnchanged (s s' : State) : Prop := s'.root = s.root

/-- No root has been published. -/
def State.unpublished (s : State) : Prop := s.root = none

end Zjson.Python
