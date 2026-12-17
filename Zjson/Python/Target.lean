/-
# Frozen target types for the Python builder

The P3 proof target from the spike, stated before any proof: the array-append
success and failure paths, the exact-size variant that steals on every outcome,
dict insertion with duplicate-key replacement, allocation and its `MemoryError`,
nested use under an object frame with a pending key, and unwind.  Every target
here is a `def : Prop`; `ParserPremises` is the one structure, and none is
proved.  The later client instantiates these types, and the parser side stays
the premise it already is.

## What each target says

* `ArrayAppendSuccess`: `PyList_Append` retained the child, so the array denotes
  the old sequence extended by exactly that child; the invocation then released
  its own temporary reference, the exception stays clear, and the frame stack,
  the unpublished root and the caller's sentinel are untouched.
* `ArrayAppendFailure`: the append left the array's denotation unchanged; the
  invocation released the temporary while the failing call's exception stayed
  active; frames, root and the caller's frame are untouched.  The child's
  temporary is the caller's responsibility after the failed call, and the target
  records it released.
* `ExactListSetSuccess`/`ExactListSetFailure`: the unfilled-slot variant is
  distinct because `PyList_SetItem` steals the child even on error.  The
  temporary is gone from `temps` in both outcomes and cleanup must not release it
  a second time; the targets exist so the two calling conventions cannot be
  confused.
* `DictSetSuccess`/`DictSetFailure`: `PyDict_SetItem` retains both arguments
  (it increfs each), so both the key's and the value's temporaries are released
  after success and after failure.  Success replaces a duplicate key without
  moving it.
* `AllocSuccess`/`AllocFailure`: a fresh object identity enters `temps`, or the
  call leaves `MemoryError` active with the heap and temporary set unchanged.
* `NestedAppendSuccess`: the same append inside an array whose parent object
  frame still holds a pending key; the outer dict's denotation is preserved, so
  the result composes with dict insertion later.
* `NestedUnwind`: the failure path from a nested position releases every
  builder-owned temporary and private frame, publishes no root and keeps the
  exception.
* `DocumentSuccess`/`DocumentFailure`: the commit rule at the root: one owned
  root is published with no temporaries left, or the invocation leaves no root.

## Preserved parser premises

`ParserPremises` restates the facts the builder consumes from the frozen public
entry (`parseBytesNativeTape`, the reference `Tape`, the token list and the
`16 + 8 * count` extent), and `ParserTarget` aliases
`Zjson.ReleaseFast.Public.publicTargetAt`.  A builder composition takes the
premises as a hypothesis; it neither reproves nor weakens them.  In particular
the builder consumes ordered records, and the exact diagnostic replay stays on
the Lean entry: the Python boundary is the raw producer's header, not
`parseBytes`'s refusal.
-/
import Zjson.Python.Ownership
import Zjson.ReleaseFast.Public.Target
import LeanLLVM.JSON.ParseNative

set_option autoImplicit false

namespace Zjson.Python

open LeanLLVM
open LeanLLVM.JSON

/-! ## Preserved parser premises -/

/-- The parser-side facts a builder composition takes unchanged: the native
entry accepted, the reference parser accepted, their token lists agree, and the
packed extent is `16 + 8 * count`. -/
structure ParserPremises (input : ByteArray) where
  native : NativeTape
  reference : Tape
  accepted : parseBytesNativeTape Limits.default input = .ok native
  nativeInput : native.input = input
  referenceInput : reference.input = input
  tokenAgreement : native.tokens = reference.tokens
  countAgreement : native.count = reference.tokens.length
  extent : native.buffer.size = 16 + 8 * native.count

/-- The frozen public parser target, named here so a builder composition can
consume it without reopening its statement. -/
def ParserTarget (input : ByteArray) : Prop :=
  Zjson.ReleaseFast.Public.publicTargetAt input

/-! ## Heap views -/

/-- An object's denotation as an array, when it is one. -/
def listAt (h : Heap) (o : ObjId) : Option (List PyValue) :=
  (h.lookup o).bind (fun v => match v with | .list xs => some xs | _ => none)

/-- An object's denotation as a dict, when it is one. -/
def dictAt (h : Heap) (o : ObjId) : Option PyDict :=
  (h.lookup o).bind (fun v => match v with | .dict d => some d | _ => none)

/-! ## Array append -/

/-- `PyList_Append` succeeded: the array is the old sequence plus the child, and
the invocation released its own child reference afterwards. -/
def ArrayAppendSuccess (s s' : State) (cf : CallerFrame) (arr child : ObjId)
    (before : List PyValue) (v : PyValue) : Prop :=
  listAt s.heap arr = some before ∧
  s.heap.lookup child = some v ∧
  listAt s'.heap arr = some (before ++ [v]) ∧
  child ∈ s.temps ∧
  s'.temps = s.temps.erase child ∧
  s'.exc = none ∧
  s'.frames = s.frames ∧
  s'.root = s.root ∧
  s.unpublished ∧
  cf.framed s s'

/-- `PyList_Append` failed: the array is unchanged, the child's temporary was
released by the caller's cleanup, and the failing call's exception is active. -/
def ArrayAppendFailure (s s' : State) (cf : CallerFrame) (arr child : ObjId)
    (before : List PyValue) (e : PyErr) : Prop :=
  listAt s.heap arr = some before ∧
  listAt s'.heap arr = some before ∧
  child ∈ s.temps ∧
  s'.temps = s.temps.erase child ∧
  s'.exc = some e ∧
  s'.frames = s.frames ∧
  s'.root = s.root ∧
  s.unpublished ∧
  cf.framed s s'

/-! ## Exact-size list set -/

/-- `PyList_SetItem` on the next unfilled slot succeeded; the child was stolen,
so its temporary is no longer the invocation's. -/
def ExactListSetSuccess (s s' : State) (cf : CallerFrame) (arr child : ObjId)
    (index : Nat) (before : List PyValue) (v : PyValue) : Prop :=
  listAt s.heap arr = some before ∧
  s.heap.lookup child = some v ∧
  index = before.length ∧
  listAt s'.heap arr = some (before ++ [v]) ∧
  child ∈ s.temps ∧
  s'.temps = s.temps.erase child ∧
  s'.exc = none ∧
  s'.frames = s.frames ∧
  s'.root = s.root ∧
  s.unpublished ∧
  cf.framed s s'

/-- `PyList_SetItem` failed after stealing the child: the array is unchanged,
the child is still removed from `temps`, and cleanup must not release it again. -/
def ExactListSetFailure (s s' : State) (cf : CallerFrame) (arr child : ObjId)
    (index : Nat) (before : List PyValue) (e : PyErr) : Prop :=
  listAt s.heap arr = some before ∧
  index = before.length ∧
  listAt s'.heap arr = some before ∧
  child ∈ s.temps ∧
  s'.temps = s.temps.erase child ∧
  s'.exc = some e ∧
  s'.frames = s.frames ∧
  s'.root = s.root ∧
  s.unpublished ∧
  cf.framed s s'

/-! ## Dict insertion -/

/-- `PyDict_SetItem` succeeded: the key's value is installed at the key's
existing position, or the pair is appended for a new key, and both argument
temporaries were released by the invocation. -/
def DictSetSuccess (s s' : State) (cf : CallerFrame) (dictObj key val : ObjId)
    (before : PyDict) (k : PyStr) (v : PyValue) : Prop :=
  dictAt s.heap dictObj = some before ∧
  s.heap.lookup key = some (.str k) ∧
  s.heap.lookup val = some v ∧
  dictAt s'.heap dictObj = some (before.insert k v) ∧
  key ∈ s.temps ∧
  val ∈ s.temps ∧
  key ≠ val ∧
  s'.temps = (s.temps.erase key).erase val ∧
  s'.exc = none ∧
  s'.frames = s.frames ∧
  s'.root = s.root ∧
  s.unpublished ∧
  cf.framed s s'

/-- `PyDict_SetItem` failed: the dict is unchanged, both argument temporaries
were released, and the failing call's exception is active. -/
def DictSetFailure (s s' : State) (cf : CallerFrame) (dictObj key val : ObjId)
    (before : PyDict) (k : PyStr) (v : PyValue) (e : PyErr) : Prop :=
  dictAt s.heap dictObj = some before ∧
  s.heap.lookup key = some (.str k) ∧
  s.heap.lookup val = some v ∧
  dictAt s'.heap dictObj = some before ∧
  key ∈ s.temps ∧
  val ∈ s.temps ∧
  key ≠ val ∧
  s'.temps = (s.temps.erase key).erase val ∧
  s'.exc = some e ∧
  s'.frames = s.frames ∧
  s'.root = s.root ∧
  s.unpublished ∧
  cf.framed s s'

/-! ## Allocation -/

/-- One fresh object id with the value's denotation, owned by the invocation. -/
def AllocSuccess (s s' : State) (cf : CallerFrame) (v : PyValue) : Prop :=
  ∃ o, o ∉ s.heap.objects ∧
    o ∉ s.temps ∧
    s'.heap = s.heap ++ [(o, v)] ∧
    s'.temps = o :: s.temps ∧
    s'.exc = none ∧
    s'.frames = s.frames ∧
    s'.root = s.root ∧
    s.unpublished ∧
    cf.framed s s'

/-- Allocation failed with `MemoryError`; the heap and the invocation's
temporary set are unchanged. -/
def AllocFailure (s s' : State) (cf : CallerFrame) : Prop :=
  s'.heap = s.heap ∧
  s'.temps = s.temps ∧
  s'.exc = some PyErr.memory ∧
  s'.frames = s.frames ∧
  s'.root = s.root ∧
  s.unpublished ∧
  cf.framed s s'

/-! ## Nested use -/

/-- An append into an array whose parent object frame still holds a pending key.
The inner array grows; the outer dict's denotation is preserved so a later
`PyDict_SetItem` composes with this result. -/
def NestedAppendSuccess (s s' : State) (cf : CallerFrame)
    (outer inner child pending : ObjId) (outerDict : PyDict)
    (pendingKey : PyStr) (before : List PyValue) (v : PyValue) : Prop :=
  s.frames = [Frame.list inner, Frame.object outer (some pending)] ∧
  dictAt s.heap outer = some outerDict ∧
  listAt s.heap inner = some before ∧
  s.heap.lookup child = some v ∧
  s.heap.lookup pending = some (.str pendingKey) ∧
  pending ∈ s.temps ∧
  pending ≠ child ∧
  s'.frames = s.frames ∧
  listAt s'.heap inner = some (before ++ [v]) ∧
  s.heap.preserves s'.heap outer ∧
  s.heap.preserves s'.heap pending ∧
  child ∈ s.temps ∧
  s'.temps = s.temps.erase child ∧
  s'.exc = none ∧
  s'.root = s.root ∧
  s.unpublished ∧
  cf.framed s s'

/-- A failure from a nested position: every private frame and every
builder-owned temporary is released, the exception stays active and no root is
published. -/
def NestedUnwind (s s' : State) (cf : CallerFrame) (e : PyErr) : Prop :=
  s'.frames = [] ∧
  s'.temps = [] ∧
  s'.exc = some e ∧
  s'.root = none ∧
  s.unpublished ∧
  cf.framed s s'

/-! ## Commit -/

/-- One owned root is published and no builder-owned reference remains. -/
def DocumentSuccess (s s' : State) (cf : CallerFrame) (rootValue : PyValue) : Prop :=
  ∃ o, s'.root = some o ∧
    s'.heap.lookup o = some rootValue ∧
    s'.temps = [] ∧
    s'.frames = [] ∧
    s'.exc = none ∧
    s.heap.preserves s'.heap cf.sentinel ∧
    cf.sentinel ∉ s'.temps

/-- The invocation leaves no root, releases every temporary and frame, and
leaves the failure's exception active. -/
def DocumentFailure (s s' : State) (cf : CallerFrame) (e : PyErr) : Prop :=
  s'.root = none ∧
  s'.temps = [] ∧
  s'.frames = [] ∧
  s'.exc = some e ∧
  s.heap.preserves s'.heap cf.sentinel ∧
  cf.sentinel ∉ s'.temps

end Zjson.Python
