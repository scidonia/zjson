/-
# Proofs for the selected candidate A builder path

The selected body is `python/src/zigolean_json_ext.zig` (blob `e3dec6dc`,
sha256 `fe865c06…`): the tape fold's `attach`, `closeFrame` and `errdefer`
paths.  This module states a small step model of those paths over the frozen P0
value and ownership types and proves the P0 targets for the array-append success
and failure outcomes, nested construction under an object frame with a pending
key, dict insertion of a completed child, allocation and its failure, cleanup,
and commit.

The trusted boundary is explicit and is not proved here.

* Each pre-structure (`ListAppendPre`, `ListAppendFailsPre`, `DictSetPre`,
  `AllocPre`) records the CPython 3.12 call's premises: the denotation the call
  reads, a clear exception, and the identity distinctness where the target
  requires it.
  Caller ownership is a field where the target needs it (`DictSetPre`,
  `AllocPre`); for append it is the separate `howned` hypothesis, because the
  target separates the call's retention from the builder's release.  Each effect structure
  (`ListAppendEffect`, `ListAppendFailureEffect`, `DictSetEffect`,
  `DictSetFailureEffect`, `AllocEffect`, `AllocFailureEffect`, `UnwindEffect`,
  `CommitEffect`) records the call's assumed outcome as equalities on the
  post-state.  The effects, not definitions of them, are what the proofs
  consume; the by-inspection relation between these structures and CPython's C
  API is the single trusted bridge.  The builder's own release steps
  (`release`, `release2`) are model definitions of `Py_DecRef` calls, not
  foreign contracts.
* `selectedBody` pins the Zig file and the exact expressions the step model
  describes, including the `errdefer` per-frame releases and the `closeFrame`
  pop/attach.  The correspondence between those expressions and the model is by
  inspection of the pinned blob; this module contains no Zig semantics, so no
  compiler or source-verification claim is made.  `ProofChecks` checks that the
  anchored expressions are present in the working file; the blob and sha256 are
  verified out of band, not by the build.  The last-close root return
  (`if (d == 1) ...`) is the transfer `CommitEffect` assumes; it is not
  separately anchored.

A frame's `obj` is not a builder temporary: `hinnerTemp` in the nested
composition is the `closeFrame` transfer that turns the completed list's frame
reference into an owned temporary before `attach` consumes it.

Nothing here models reference counts, CPython's allocator, or the parser.  The
parser premises are carried unchanged by `DocumentRun`.
-/
import Zjson.Python.Target

set_option autoImplicit false

namespace Zjson.Python

/-! ## The selected body -/

/-- The pinned candidate A body and the expressions each modelled step stands
for.  The strings are source anchors, not a parser of Zig. -/
structure SourceAnchor where
  path : String
  blob : String
  sha256 : String
  appendCall : String
  callerRelease : String
  dictSetCall : String
  keyRelease : String
  errdeferHead : String
  errdeferOwned : String
  errdeferRoot : String
  errdeferFrames : String
  errdeferKey : String
  errdeferObj : String
  closeFrame : String
  closeAttach : String
  closePop : String
deriving Repr

/-- The body read for this proof.  `git hash-object` of the file is the blob
id; the sha256 is over the same bytes.  Both were checked against the worktree
when the proof was written; the build checks the anchors only. -/
def selectedBody : SourceAnchor :=
  { path := "python/src/zigolean_json_ext.zig"
    blob := "e3dec6dc8273c33ab7801a231302939a00c2e68d"
    sha256 := "fe865c06e8a243cc570858cfd3e66daf0354e4cef6440ed3849934169b228eb6"
    appendCall := "if (PyList_Append(f.obj, val) != 0) return error.PyError;"
    callerRelease := "Py_DecRef(val);"
    dictSetCall := "if (PyDict_SetItem(f.obj, f.key, val) != 0) return error.PyError;"
    keyRelease := "Py_DecRef(f.key);"
    errdeferHead := "errdefer {"
    errdeferOwned := "if (owned) |o| Py_DecRef(o);"
    errdeferRoot := "if (root) |o| Py_DecRef(o);"
    errdeferFrames := "for (frames[0..depth]) |f| {"
    errdeferKey := "if (f.key) |k| Py_DecRef(k);"
    errdeferObj := "if (f.obj) |o| Py_DecRef(o);"
    closeFrame := "fn closeFrame(frames: *[max_frames]Frame, depth: *usize) Fail!?*PyObject {"
    closeAttach := "try attach(&frames[d - 2], child);"
    closePop := "depth.* = d - 1;" }

/-! ## Heap and lookup lemmas -/

theorem Heap.lookup_set_self (h : Heap) (o : ObjId) (v w : PyValue)
    (hlook : h.lookup o = some w) : (h.set o v).lookup o = some v := by
  unfold Heap.set Heap.lookup at *
  rw [List.find?_map]
  simp only [Function.comp_def]
  have hpred : (fun e => decide ((if e.1 = o then (e.1, v) else e).1 = o))
      = (fun (e : ObjId × PyValue) => decide (e.1 = o)) := by
    funext e
    by_cases h : e.1 = o <;> simp [h]
  rw [hpred]
  simp only [Option.map_map]
  obtain ⟨e : ObjId × PyValue, hfind, hw⟩ := (Option.map_eq_some_iff (f := fun e : ObjId × PyValue => e.2)).mp hlook
  have he : e.1 = o :=
    of_decide_eq_true (List.find?_some (p := fun (e : ObjId × PyValue) => decide (e.1 = o)) hfind)
  rw [hfind]
  simp [he]

theorem Heap.lookup_set_ne (h : Heap) (o o' : ObjId) (v : PyValue)
    (hne : o ≠ o') : (h.set o' v).lookup o = h.lookup o := by
  unfold Heap.set Heap.lookup
  rw [List.find?_map]
  simp only [Function.comp_def]
  have hpred : (fun e => decide ((if e.1 = o' then (e.1, v) else e).1 = o))
      = (fun (e : ObjId × PyValue) => decide (e.1 = o)) := by
    funext e
    by_cases h : e.1 = o' <;> simp [h]
  rw [hpred]
  simp only [Option.map_map]
  cases hf : List.find? (p := fun (e : ObjId × PyValue) => decide (e.1 = o)) h with
  | none => simp
  | some e =>
      have he : e.1 = o :=
        of_decide_eq_true (List.find?_some (p := fun (e : ObjId × PyValue) => decide (e.1 = o)) hf)
      have hne' : e.1 ≠ o' := by rw [he]; exact hne
      simp [hne']

theorem listAt_set_self (h : Heap) (o : ObjId) (xs : List PyValue) (w : PyValue)
    (hlook : h.lookup o = some w) :
    listAt (h.set o (.list xs)) o = some xs := by
  unfold listAt
  rw [Heap.lookup_set_self h o (.list xs) w hlook]
  rfl

theorem Heap.preserves_set_ne (h : Heap) (o o' : ObjId) (v : PyValue)
    (hne : o ≠ o') : h.preserves (h.set o' v) o := by
  unfold Heap.preserves
  exact (Heap.lookup_set_ne h o o' v hne).symm

theorem Heap.lookup_append_of_ne (h : Heap) (o o' : ObjId) (v : PyValue)
    (hne : o ≠ o') : (h ++ [(o', v)]).lookup o = h.lookup o := by
  unfold Heap.lookup
  rw [List.find?_append]
  have hnone : List.find? (fun (e : ObjId × PyValue) => decide (e.1 = o)) [(o', v)] = none := by
    simp [hne.symm]
  rw [hnone]
  simp

theorem listAt_lookup {h : Heap} {o : ObjId} {xs : List PyValue}
    (hh : listAt h o = some xs) : h.lookup o = some (.list xs) := by
  unfold listAt at hh
  cases hl : Heap.lookup h o with
  | none => simp [hl] at hh
  | some v =>
      cases v <;> simp [hl] at hh
      case list xs' =>
        subst hh
        rfl

theorem dictAt_lookup {h : Heap} {o : ObjId} {d : PyDict}
    (hh : dictAt h o = some d) : h.lookup o = some (.dict d) := by
  unfold dictAt at hh
  cases hl : Heap.lookup h o with
  | none => simp [hl] at hh
  | some v =>
      cases v <;> simp [hl] at hh
      case dict d' =>
        subst hh
        rfl

theorem dictAt_set_self (h : Heap) (o : ObjId) (d : PyDict) (w : PyValue)
    (hlook : h.lookup o = some w) :
    dictAt (h.set o (.dict d)) o = some d := by
  unfold dictAt
  rw [Heap.lookup_set_self h o (.dict d) w hlook]
  rfl


/-! ## The call contracts

Each `…Pre` structure records the premises under which the CPython 3.12 call is
made.  The `…Effect` structure is the call's assumed outcome: the post-state
equalities the frozen target consumes.  They are the trusted boundary for the
foreign call; the builder's own release step is `release` below. -/

def release (s : State) (child : ObjId) : State :=
  { s with temps := s.temps.erase child }

def release2 (s : State) (key val : ObjId) : State :=
  { s with temps := (s.temps.erase key).erase val }

structure ListAppendPre (s : State) (arr child : ObjId)
    (before : List PyValue) (v : PyValue) : Prop where
  listBefore : listAt s.heap arr = some before
  childValue : s.heap.lookup child = some v
  excClear : s.exc = none

/-- `PyList_Append` returned 0: the list retains the child; the caller still
owns its reference. -/
structure ListAppendEffect (s s₁ : State) (arr child : ObjId)
    (before : List PyValue) (v : PyValue) : Prop where
  heapAfter : s₁.heap = s.heap.set arr (.list (before ++ [v]))
  tempsAfter : s₁.temps = s.temps
  framesAfter : s₁.frames = s.frames
  rootAfter : s₁.root = s.root
  excAfter : s₁.exc = none

structure ListAppendFailsPre (s : State) (arr child : ObjId)
    (before : List PyValue) : Prop where
  listBefore : listAt s.heap arr = some before
  excClear : s.exc = none

/-- `PyList_Append` returned -1 with an exception: the list is unchanged and
the caller still owns its reference. -/
structure ListAppendFailureEffect (s s₁ : State) (e : PyErr) : Prop where
  heapAfter : s₁.heap = s.heap
  tempsAfter : s₁.temps = s.temps
  framesAfter : s₁.frames = s.frames
  rootAfter : s₁.root = s.root
  excAfter : s₁.exc = some e

structure DictSetPre (s : State) (dictObj key val : ObjId)
    (before : PyDict) (k : PyStr) (v : PyValue) : Prop where
  dictBefore : dictAt s.heap dictObj = some before
  keyValue : s.heap.lookup key = some (.str k)
  valValue : s.heap.lookup val = some v
  keyTemp : key ∈ s.temps
  valTemp : val ∈ s.temps
  keyNeVal : key ≠ val
  excClear : s.exc = none

/-- `PyDict_SetItem` returned 0: the dict has the inserted member and retains
both arguments; the caller still owns both references. -/
structure DictSetEffect (s s₁ : State) (dictObj : ObjId) (before : PyDict)
    (k : PyStr) (v : PyValue) : Prop where
  heapAfter : s₁.heap = s.heap.set dictObj (.dict (before.insert k v))
  tempsAfter : s₁.temps = s.temps
  framesAfter : s₁.frames = s.frames
  rootAfter : s₁.root = s.root
  excAfter : s₁.exc = none

/-- `PyDict_SetItem` returned -1 with an exception: the dict is unchanged and
the caller still owns both arguments. -/
structure DictSetFailureEffect (s s₁ : State) (e : PyErr) : Prop where
  heapAfter : s₁.heap = s.heap
  tempsAfter : s₁.temps = s.temps
  framesAfter : s₁.frames = s.frames
  rootAfter : s₁.root = s.root
  excAfter : s₁.exc = some e

structure AllocPre (s : State) (o : ObjId) (v : PyValue) : Prop where
  fresh : o ∉ s.heap.objects
  notTemp : o ∉ s.temps
  excClear : s.exc = none

/-- Allocation returned a fresh owned reference. -/
structure AllocEffect (s s₁ : State) (o : ObjId) (v : PyValue) : Prop where
  heapAfter : s₁.heap = s.heap ++ [(o, v)]
  tempsAfter : s₁.temps = o :: s.temps
  framesAfter : s₁.frames = s.frames
  rootAfter : s₁.root = s.root
  excAfter : s₁.exc = none

/-- Allocation failed with `MemoryError`; no reference was created. -/
structure AllocFailureEffect (s s₁ : State) : Prop where
  heapAfter : s₁.heap = s.heap
  tempsAfter : s₁.temps = s.temps
  framesAfter : s₁.frames = s.frames
  rootAfter : s₁.root = s.root
  excAfter : s₁.exc = some PyErr.memory

/-- The `errdefer` block's post-state: every private frame and builder-owned
temporary is gone, the failing exception is active, no root is published, and
the caller's sentinel denotation is unchanged.  The released set itself is the
trusted body relation, not a Lean computation. -/
structure UnwindEffect (s s₁ : State) (cf : CallerFrame) (e : PyErr) : Prop where
  framesAfter : s₁.frames = []
  tempsAfter : s₁.temps = []
  excAfter : s₁.exc = some e
  rootAfter : s₁.root = none
  heapPreserves : s.heap.preserves s₁.heap cf.sentinel

/-- The commit step: one owned root is published, the builder's temporaries and
frames are gone, the exception is clear, and the caller's sentinel is unchanged. -/
structure CommitEffect (s s₁ : State) (cf : CallerFrame) (rootObj : ObjId)
    (rootValue : PyValue) : Prop where
  rootAfter : s₁.root = some rootObj
  heapLookup : s₁.heap.lookup rootObj = some rootValue
  tempsAfter : s₁.temps = []
  framesAfter : s₁.frames = []
  excAfter : s₁.exc = none
  heapPreserves : s.heap.preserves s₁.heap cf.sentinel

/-! ## Array append -/

theorem append_success
    {s s₁ : State} {cf : CallerFrame} {arr child : ObjId}
    {before : List PyValue} {v : PyValue}
    (pre : ListAppendPre s arr child before v)
    (eff : ListAppendEffect s s₁ arr child before v)
    (howned : child ∈ s.temps)
    (hframe : cf.framed s s)
    (hdisj : cf.sentinel ≠ arr)
    (hroot : s.unpublished) :
    ArrayAppendSuccess s (release s₁ child) cf arr child before v := by
  obtain ⟨hsent, hsent', hpres⟩ := hframe
  have hsc : cf.sentinel ≠ child := by
    intro h; subst h; exact hsent howned
  refine ⟨pre.listBefore, pre.childValue, ?_, howned, ?_, eff.excAfter, ?_, ?_,
    hroot, hsent, ?_, ?_⟩
  · simp only [release]
    rw [eff.heapAfter]
    exact listAt_set_self s.heap arr (before ++ [v]) (.list before)
      (listAt_lookup pre.listBefore)
  · simp [release, eff.tempsAfter]
  · simp [release, eff.framesAfter]
  · simp [release, eff.rootAfter]
  · simpa [release, eff.tempsAfter] using
      (show cf.sentinel ∉ s.temps.erase child from
        fun hm => hsent ((List.mem_erase_of_ne hsc).mp hm))
  · simp only [release]
    rw [eff.heapAfter]
    exact Heap.preserves_set_ne s.heap cf.sentinel arr (.list (before ++ [v])) hdisj

theorem append_failure
    {s s₁ : State} {cf : CallerFrame} {arr child : ObjId}
    {before : List PyValue} {e : PyErr}
    (pre : ListAppendFailsPre s arr child before)
    (eff : ListAppendFailureEffect s s₁ e)
    (howned : child ∈ s.temps)
    (hframe : cf.framed s s)
    (hroot : s.unpublished) :
    ArrayAppendFailure s (release s₁ child) cf arr child before e := by
  obtain ⟨hsent, hsent', hpres⟩ := hframe
  have hsc : cf.sentinel ≠ child := by
    intro h; subst h; exact hsent howned
  refine ⟨pre.listBefore, ?_, howned, ?_, eff.excAfter, ?_, ?_, hroot, hsent, ?_, ?_⟩
  · simp only [release]
    rw [eff.heapAfter]
    exact pre.listBefore
  · simp [release, eff.tempsAfter]
  · simp [release, eff.framesAfter]
  · simp [release, eff.rootAfter]
  · simpa [release, eff.tempsAfter] using
      (show cf.sentinel ∉ s.temps.erase child from
        fun hm => hsent ((List.mem_erase_of_ne hsc).mp hm))
  · simp only [release]
    rw [eff.heapAfter]
    exact hpres

theorem nested_append_success
    {s s₁ : State} {cf : CallerFrame}
    {outer inner child pending : ObjId} {outerDict : PyDict}
    {pendingKey : PyStr} {before : List PyValue} {v : PyValue}
    (hframes : s.frames = [Frame.list inner, Frame.object outer (some pending)])
    (houter : dictAt s.heap outer = some outerDict)
    (hinner : listAt s.heap inner = some before)
    (hpending : s.heap.lookup pending = some (.str pendingKey))
    (hptemp : pending ∈ s.temps)
    (hne : pending ≠ child)
    (howned : child ∈ s.temps)
    (hio : inner ≠ outer)
    (hpi : pending ≠ inner)
    (hci : child ≠ inner)
    (pre : ListAppendPre s inner child before v)
    (eff : ListAppendEffect s s₁ inner child before v)
    (hframe : cf.framed s s)
    (hdisj : cf.sentinel ≠ inner)
    (hroot : s.unpublished) :
    NestedAppendSuccess s (release s₁ child) cf
      outer inner child pending outerDict pendingKey before v := by
  obtain ⟨hsent, hsent', hpres⟩ := hframe
  have hsc : cf.sentinel ≠ child := by
    intro h; subst h; exact hsent howned
  have hlookInner : s.heap.lookup inner = some (.list before) :=
    listAt_lookup hinner
  refine ⟨hframes, houter, hinner, pre.childValue, hpending, hptemp, hne, ?_,
    ?_, ?_, ?_, howned, ?_, eff.excAfter, ?_, hroot, hsent, ?_, ?_⟩
  · simp [release, eff.framesAfter]
  · simp only [release]
    rw [eff.heapAfter]
    exact listAt_set_self s.heap inner (before ++ [v]) (.list before) hlookInner
  · simp only [release]
    rw [eff.heapAfter]
    exact Heap.preserves_set_ne s.heap outer inner (.list (before ++ [v])) hio.symm
  · simp only [release]
    rw [eff.heapAfter]
    exact Heap.preserves_set_ne s.heap pending inner (.list (before ++ [v])) hpi
  · simp [release, eff.tempsAfter]
  · simp [release, eff.rootAfter]
  · simpa [release, eff.tempsAfter] using
      (show cf.sentinel ∉ s.temps.erase child from
        fun hm => hsent ((List.mem_erase_of_ne hsc).mp hm))
  · simp only [release]
    rw [eff.heapAfter]
    exact Heap.preserves_set_ne s.heap cf.sentinel inner (.list (before ++ [v])) hdisj

/-! ## Cleanup and commit -/

theorem unwind_nested
    {s s₁ : State} {cf : CallerFrame} {e : PyErr}
    (eff : UnwindEffect s s₁ cf e)
    (hframe : cf.framed s s)
    (hroot : s.unpublished) :
    NestedUnwind s s₁ cf e := by
  obtain ⟨hsent, hsent', hpres⟩ := hframe
  refine ⟨eff.framesAfter, eff.tempsAfter, eff.excAfter, eff.rootAfter, hroot,
    hsent, ?_, eff.heapPreserves⟩
  rw [eff.tempsAfter]
  simp

theorem unwind_document
    {s s₁ : State} {cf : CallerFrame} {e : PyErr}
    (eff : UnwindEffect s s₁ cf e) :
    DocumentFailure s s₁ cf e := by
  refine ⟨eff.rootAfter, eff.tempsAfter, eff.framesAfter, eff.excAfter,
    eff.heapPreserves, ?_⟩
  rw [eff.tempsAfter]
  simp

/-! ## Dict insertion -/

theorem dict_set_success
    {s s₁ : State} {cf : CallerFrame} {dictObj key val : ObjId}
    {before : PyDict} {k : PyStr} {v : PyValue}
    (pre : DictSetPre s dictObj key val before k v)
    (eff : DictSetEffect s s₁ dictObj before k v)
    (hframe : cf.framed s s)
    (hdisj : cf.sentinel ≠ dictObj)
    (hroot : s.unpublished) :
    DictSetSuccess s (release2 s₁ key val) cf dictObj key val before k v := by
  obtain ⟨hsent, hsent', hpres⟩ := hframe
  have hsk : cf.sentinel ≠ key := by
    intro h; subst h; exact hsent pre.keyTemp
  have hsv : cf.sentinel ≠ val := by
    intro h; subst h; exact hsent pre.valTemp
  refine ⟨pre.dictBefore, pre.keyValue, pre.valValue, ?_, pre.keyTemp, pre.valTemp,
    pre.keyNeVal, ?_, eff.excAfter, eff.framesAfter, eff.rootAfter,
    hroot, hsent, ?_, ?_⟩
  · simp only [release2]
    rw [eff.heapAfter]
    exact dictAt_set_self s.heap dictObj (before.insert k v) (.dict before)
      (dictAt_lookup pre.dictBefore)
  · simp [release2, eff.tempsAfter]
  · simp only [release2]
    rw [eff.tempsAfter]
    simpa using
      (show cf.sentinel ∉ (s.temps.erase key).erase val from
        fun hm =>
          hsent ((List.mem_erase_of_ne hsk).mp
            ((List.mem_erase_of_ne hsv).mp hm)))
  · simp only [release2]
    rw [eff.heapAfter]
    exact Heap.preserves_set_ne s.heap cf.sentinel dictObj
      (.dict (before.insert k v)) hdisj

theorem dict_set_failure
    {s s₁ : State} {cf : CallerFrame} {dictObj key val : ObjId}
    {before : PyDict} {k : PyStr} {v : PyValue} {e : PyErr}
    (pre : DictSetPre s dictObj key val before k v)
    (eff : DictSetFailureEffect s s₁ e)
    (hframe : cf.framed s s)
    (hroot : s.unpublished) :
    DictSetFailure s (release2 s₁ key val) cf dictObj key val before k v e := by
  obtain ⟨hsent, hsent', hpres⟩ := hframe
  have hsk : cf.sentinel ≠ key := by
    intro h; subst h; exact hsent pre.keyTemp
  have hsv : cf.sentinel ≠ val := by
    intro h; subst h; exact hsent pre.valTemp
  refine ⟨pre.dictBefore, pre.keyValue, pre.valValue, ?_, pre.keyTemp, pre.valTemp,
    pre.keyNeVal, ?_, eff.excAfter, eff.framesAfter, eff.rootAfter,
    hroot, hsent, ?_, ?_⟩
  · simp only [release2]
    rw [eff.heapAfter]
    exact pre.dictBefore
  · simp [release2, eff.tempsAfter]
  · simp only [release2]
    rw [eff.tempsAfter]
    simpa using
      (show cf.sentinel ∉ (s.temps.erase key).erase val from
        fun hm =>
          hsent ((List.mem_erase_of_ne hsk).mp
            ((List.mem_erase_of_ne hsv).mp hm)))
  · simp only [release2]
    rw [eff.heapAfter]
    exact hpres

theorem dictAt_preserves {h h' : Heap} {o : ObjId} {d : PyDict}
    (hp : h.preserves h' o) (hd : dictAt h o = some d) : dictAt h' o = some d := by
  unfold dictAt at *
  rw [hp] at hd
  exact hd

theorem nested_append_then_dict_set_success
    {s s₁ s₂ : State} {cf : CallerFrame}
    {outer inner child pending : ObjId} {outerDict : PyDict}
    {pendingKey : PyStr} {before : List PyValue} {v : PyValue}
    (h : NestedAppendSuccess s s₁ cf outer inner child pending outerDict pendingKey before v)
    (hinnerTemp : inner ∈ s₁.temps)
    (hkeyVal : pending ≠ inner)
    (eff : DictSetEffect s₁ s₂ outer outerDict pendingKey (.list (before ++ [v])))
    (hdisj : cf.sentinel ≠ outer) :
    DictSetSuccess s₁ (release2 s₂ pending inner) cf outer pending inner outerDict pendingKey
      (.list (before ++ [v])) := by
  rcases h with ⟨hframes, houter, hinner, hchild, hpending, hptemp, hne,
    hframes', hinnerAfter, hpresOuter, hpresPending, howned, htemps, hexc,
    hroot, hunpub, hsent, hsent', hpres⟩
  have hkeyValue : s₁.heap.lookup pending = some (.str pendingKey) := by
    rw [← hpresPending]
    exact hpending
  have hdictBefore : dictAt s₁.heap outer = some outerDict :=
    dictAt_preserves hpresOuter houter
  have hvalValue : s₁.heap.lookup inner = some (.list (before ++ [v])) :=
    listAt_lookup hinnerAfter
  have hkeyTemp : pending ∈ s₁.temps := by
    rw [htemps]
    exact (List.mem_erase_of_ne hne).mpr hptemp
  have hunpub' : s₁.unpublished := by
    unfold State.unpublished at *
    rw [hroot]
    exact hunpub
  have hframe' : cf.framed s₁ s₁ := ⟨hsent', hsent', rfl⟩
  exact dict_set_success
    ⟨hdictBefore, hkeyValue, hvalValue, hkeyTemp, hinnerTemp, hkeyVal, hexc⟩
    eff hframe' hdisj hunpub'

theorem injected_failure_after_child
    {s s₁ s₂ s₃ : State} {cf : CallerFrame}
    {outer inner child pending : ObjId} {outerDict : PyDict}
    {pendingKey : PyStr} {before : List PyValue} {v : PyValue} {e : PyErr}
    (h : NestedAppendSuccess s s₁ cf outer inner child pending outerDict pendingKey before v)
    (hinnerTemp : inner ∈ s₁.temps)
    (hkeyVal : pending ≠ inner)
    (eff : DictSetFailureEffect s₁ s₂ e)
    (unwind : UnwindEffect (release2 s₂ pending inner) s₃ cf e) :
    DictSetFailure s₁ (release2 s₂ pending inner) cf outer pending inner outerDict
        pendingKey (.list (before ++ [v])) e
      ∧ DocumentFailure (release2 s₂ pending inner) s₃ cf e := by
  rcases h with ⟨hframes, houter, hinner, hchild, hpending, hptemp, hne,
    hframes', hinnerAfter, hpresOuter, hpresPending, howned, htemps, hexc,
    hroot, hunpub, hsent, hsent', hpres⟩
  have hkeyValue : s₁.heap.lookup pending = some (.str pendingKey) := by
    rw [← hpresPending]
    exact hpending
  have hdictBefore : dictAt s₁.heap outer = some outerDict :=
    dictAt_preserves hpresOuter houter
  have hvalValue : s₁.heap.lookup inner = some (.list (before ++ [v])) :=
    listAt_lookup hinnerAfter
  have hkeyTemp : pending ∈ s₁.temps := by
    rw [htemps]
    exact (List.mem_erase_of_ne hne).mpr hptemp
  have hunpub' : s₁.unpublished := by
    unfold State.unpublished at *
    rw [hroot]
    exact hunpub
  have hframe' : cf.framed s₁ s₁ := ⟨hsent', hsent', rfl⟩
  refine ⟨dict_set_failure
    ⟨hdictBefore, hkeyValue, hvalValue, hkeyTemp, hinnerTemp, hkeyVal, hexc⟩
    eff hframe' hunpub', ?_⟩
  exact unwind_document unwind

/-! ## Allocation -/

theorem alloc_success
    {s s₁ : State} {cf : CallerFrame} {o : ObjId} {v : PyValue}
    (pre : AllocPre s o v)
    (eff : AllocEffect s s₁ o v)
    (hframe : cf.framed s s)
    (hdisj : cf.sentinel ≠ o)
    (hroot : s.unpublished) :
    AllocSuccess s s₁ cf v := by
  obtain ⟨hsent, hsent', hpres⟩ := hframe
  refine ⟨o, pre.fresh, pre.notTemp, eff.heapAfter, eff.tempsAfter, eff.excAfter,
    eff.framesAfter, eff.rootAfter, hroot, hsent, ?_, ?_⟩
  · rw [eff.tempsAfter]
    intro h
    rw [List.mem_cons] at h
    rcases h with h | h
    · exact hdisj h
    · exact hsent h
  · rw [eff.heapAfter]
    change s.heap.lookup cf.sentinel = (s.heap ++ [(o, v)]).lookup cf.sentinel
    rw [Heap.lookup_append_of_ne s.heap cf.sentinel o v hdisj]

theorem alloc_failure
    {s s₁ : State} {cf : CallerFrame}
    (eff : AllocFailureEffect s s₁)
    (hframe : cf.framed s s)
    (hroot : s.unpublished) :
    AllocFailure s s₁ cf := by
  obtain ⟨hsent, hsent', hpres⟩ := hframe
  refine ⟨eff.heapAfter, eff.tempsAfter, eff.excAfter, eff.framesAfter,
    eff.rootAfter, hroot, hsent, ?_, ?_⟩
  · simpa [eff.tempsAfter] using hsent
  · simpa [eff.heapAfter] using hpres

/-! ## Commit -/

theorem document_success
    {s s₁ : State} {cf : CallerFrame} {rootObj : ObjId} {rootValue : PyValue}
    (eff : CommitEffect s s₁ cf rootObj rootValue) :
    DocumentSuccess s s₁ cf rootValue := by
  exact ⟨rootObj, eff.rootAfter, eff.heapLookup, eff.tempsAfter, eff.framesAfter,
    eff.excAfter, eff.heapPreserves, by rw [eff.tempsAfter]; simp⟩

/-! ## Composition with the parser premises -/

structure DocumentRun (input : ByteArray) (cf : CallerFrame)
    (s s' : State) (rootValue : PyValue) where
  premises : ParserPremises input
  success : DocumentSuccess s s' cf rootValue

def document_run_compose
    {input : ByteArray} {cf : CallerFrame} {s s' : State} {rootValue : PyValue}
    (pp : ParserPremises input)
    (h : DocumentSuccess s s' cf rootValue) :
    DocumentRun input cf s s' rootValue :=
  ⟨pp, h⟩

end Zjson.Python
