/-
# A second client: the dict builder from typed key/value pairs

`BuilderPath` proves the array-append and object-building steps of candidate A.
This module instantiates the same frozen targets for a second client: a builder
that folds two equal-length tuples into one dict, the `_zigolean_dict` extension.
A pair of borrowed objects is named by `Pair`; the invocation obtains one owned
reference to each (`acquire`, with `AcquirePre` recording the borrowed
denotations), calls `PyDict_SetItem`, and releases both references again
(`release2`).  `Builds` is the trace of those steps, carrying the dict's
denotation as its fold.

The success theorem composes `alloc_success` for the dict's own allocation and
`document_success` for the commit, and proves the fold denotation together with
the frame, root and temporary invariants.  The failure theorems consume
`alloc_failure` and `dict_set_failure`, and close through `unwind_document`.
The injected-insertion branch is the same cleanup as a failed `PyDict_SetItem`:
its `DictSetFailureEffect` is manufactured by the client's injection check, not
by a CPython call, and `injection_failure` states it as an explicit premise.

The frozen targets do carry `cf.framed s s'` on success and failure, including
the sentinel's non-membership and heap preservation.  What they do not carry is
framing across a step that is not a target: `DictSetEffect` records the call's
outcome only, so the trace derives each step's sentinel framing from
`DictSetEffect.heapAfter` plus `cf.sentinel ≠ dictObj`; the acquire step is
framed separately by `acquire_framed`.

The control arm proves the dict denotation's key-order and pointwise-lookup
projections as a pure fold over `PyDict.insert`, with no `State`, ownership or
foreign-call premise, so the observable content of the success postcondition can
be read independently of the reference model.  It does not restate the single
`dictAt` proposition.

Model boundary, reported rather than patched: the frozen targets require
`key ≠ val`, so two owned references to one object are unrepresentable.  A call
whose key and value are the same object, a non-`str` key, or a value without a
`PyValue` denotation is runtime behavior outside the kernel claim.
-/
import Zjson.Python.BuilderPath

set_option autoImplicit false

namespace Zjson.Python

/-! ### The client's pair and its acquisition step -/

/-- One borrowed key/value pair of the invocation, with the denotations the
borrowed objects carry. -/
structure Pair where
  keyObj : ObjId
  valObj : ObjId
  key : PyStr
  val : PyValue
deriving Repr

/-- The invocation owns one reference to the key and one to the value; they
join the builder's temporaries. -/
def acquire (s : State) (key val : ObjId) : State :=
  { s with temps := key :: val :: s.temps }

/-- The premises of the acquisition: the borrowed objects denote the pair and
are distinct, neither is already owned, and no exception is active.  The
`keyNotTemp`/`valNotTemp` fields record the caller's freshness premise; the
proofs do not need them because each `Builds` step acquires its own pair and the
trace never re-acquires an id it still owns, so they are modelling premises
rather than used hypotheses. -/
structure AcquirePre (s : State) (key val : ObjId) (k : PyStr) (v : PyValue) :
    Prop where
  keyValue : s.heap.lookup key = some (.str k)
  valValue : s.heap.lookup val = some v
  keyNeVal : key ≠ val
  keyNotTemp : key ∉ s.temps
  valNotTemp : val ∉ s.temps
  excClear : s.exc = none

/-- A run of pairs never names the caller's sentinel or the dict being built in
any key or value position, so setting each pair cannot disturb either. -/
def PairsAvoid (cf : CallerFrame) (dictObj : ObjId) (pairs : List Pair) : Prop :=
  ∀ p ∈ pairs, cf.sentinel ≠ p.keyObj ∧ cf.sentinel ≠ p.valObj ∧
    dictObj ≠ p.keyObj ∧ dictObj ≠ p.valObj

/-! ### The build trace -/

/-- A completed prefix of insertions.  `cons` starts the dictionary at `d`,
installs one pair, and hands `d.insert p.key p.val` to the rest of the trace. -/
inductive Builds (cf : CallerFrame) (dictObj : ObjId) :
    State → List Pair → PyDict → State → Prop
  | nil {s d} (h : dictAt s.heap dictObj = some d) : Builds cf dictObj s [] d s
  | cons {s s₁ s₂ p rest d}
      (hpre : AcquirePre s p.keyObj p.valObj p.key p.val)
      (heff : DictSetEffect (acquire s p.keyObj p.valObj) s₁ dictObj d p.key p.val)
      (hrest : Builds cf dictObj (release2 s₁ p.keyObj p.valObj) rest
        (d.insert p.key p.val) s₂) :
      Builds cf dictObj s (p :: rest) d s₂

/-! ### Client-local heap and framing lemmas -/

theorem Heap.preserves_trans {h₁ h₂ h₃ : Heap} {o : ObjId}
    (h : h₁.preserves h₂ o) (h' : h₂.preserves h₃ o) : h₁.preserves h₃ o :=
  h.trans h'

/-- Appending a fresh object makes it denote the appended value. -/
theorem Heap.lookup_append_self {h : Heap} {o : ObjId} {v : PyValue}
    (hfresh : o ∉ h.objects) : (h ++ [(o, v)]).lookup o = some v := by
  unfold Heap.lookup
  rw [List.find?_append]
  have hnone : List.find? (fun e : ObjId × PyValue => decide (e.1 = o)) h = none := by
    rw [List.find?_eq_none]
    intro e he hp
    have hmem : e.1 ∈ h.objects :=
      List.mem_map_of_mem (f := fun e : ObjId × PyValue => e.1) he
    have hne : e.1 ≠ o := fun hEq => hfresh (hEq ▸ hmem)
    exact hne (of_decide_eq_true hp)
  rw [hnone]
  simp

/-- The freshly allocated dict denotes its initial contents after allocation. -/
theorem dictAt_append_self (h : Heap) (o : ObjId) (d : PyDict)
    (hfresh : o ∉ h.objects) : dictAt (h ++ [(o, .dict d)]) o = some d := by
  unfold dictAt
  rw [Heap.lookup_append_self (h := h) (o := o) (v := .dict d) hfresh]
  rfl

theorem CallerFrame.framed_trans {cf : CallerFrame} {s₁ s₂ s₃ : State}
    (h : cf.framed s₁ s₂) (h' : cf.framed s₂ s₃) : cf.framed s₁ s₃ := by
  obtain ⟨h₁, _, h₂⟩ := h
  obtain ⟨_, h₃, h₄⟩ := h'
  exact ⟨h₁, h₃, Heap.preserves_trans h₂ h₄⟩

/-- Acquiring references to two objects leaves the caller's sentinel framed,
provided the two objects are not the sentinel. -/
theorem acquire_framed {s₀ s : State} {cf : CallerFrame} {key val : ObjId}
    {k : PyStr} {v : PyValue}
    (_pre : AcquirePre s key val k v) (h : cf.framed s₀ s)
    (hsk : cf.sentinel ≠ key) (hsv : cf.sentinel ≠ val) :
    cf.framed s₀ (acquire s key val) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hacq : cf.sentinel ∉ (acquire s key val).temps := by
    change cf.sentinel ∉ key :: val :: s.temps
    intro hm
    rcases List.mem_cons.mp hm with hk | hm
    · exact hsk hk
    · rcases List.mem_cons.mp hm with hv | hm
      · exact hsv hv
      · exact h₂ hm
  exact ⟨h₁, hacq, by simpa [acquire] using h₃⟩

/-- The acquisition supplies the frozen `PyDict_SetItem` precondition for the
pair, given the dict's current denotation. -/
theorem acquire_dict_set_pre {s : State} {dictObj key val : ObjId}
    {d : PyDict} {k : PyStr} {v : PyValue}
    (pre : AcquirePre s key val k v) (hd : dictAt s.heap dictObj = some d) :
    DictSetPre (acquire s key val) dictObj key val d k v := by
  refine ⟨?_, pre.keyValue, pre.valValue, ?_, ?_, pre.keyNeVal, pre.excClear⟩
  · show dictAt s.heap dictObj = some d
    exact hd
  · show key ∈ key :: val :: s.temps
    exact List.mem_cons_self
  · show val ∈ key :: val :: s.temps
    exact List.mem_cons_of_mem key List.mem_cons_self

/-! ### Success -/

/-- One trace step, discharged by the frozen success law: `dict_set_success`
gives the dict's denotation after the pair's release as `d.insert k v`, and the
target's final framing conjunct supplies the post-state sentinel fact. -/
theorem dict_set_step_success
    {s s₁ : State} {cf : CallerFrame} {dictObj : ObjId} {p : Pair} {d : PyDict}
    (hpre : AcquirePre s p.keyObj p.valObj p.key p.val)
    (hd : dictAt s.heap dictObj = some d)
    (heff : DictSetEffect (acquire s p.keyObj p.valObj) s₁ dictObj d p.key p.val)
    (hframe : cf.framed s s) (hdisj : cf.sentinel ≠ dictObj)
    (hsk : cf.sentinel ≠ p.keyObj) (hsv : cf.sentinel ≠ p.valObj)
    (hroot : s.unpublished) :
    dictAt (release2 s₁ p.keyObj p.valObj).heap dictObj =
        some (d.insert p.key p.val) ∧
    cf.sentinel ∉ (release2 s₁ p.keyObj p.valObj).temps ∧
    (release2 s₁ p.keyObj p.valObj).unpublished := by
  have hframe_acq : cf.framed s (acquire s p.keyObj p.valObj) :=
    acquire_framed hpre hframe hsk hsv
  obtain ⟨_, hacq, _⟩ := hframe_acq
  have hframe_acq' : cf.framed (acquire s p.keyObj p.valObj)
      (acquire s p.keyObj p.valObj) := ⟨hacq, hacq, rfl⟩
  have hunpub_acq : (acquire s p.keyObj p.valObj).unpublished := by
    unfold State.unpublished at hroot ⊢
    exact hroot
  have hsucc : DictSetSuccess (acquire s p.keyObj p.valObj)
      (release2 s₁ p.keyObj p.valObj) cf dictObj p.keyObj p.valObj
      d p.key p.val :=
    dict_set_success (acquire_dict_set_pre hpre hd) heff hframe_acq' hdisj hunpub_acq
  obtain ⟨_, _, _, hdictAfter, _, _, _, _, _, _, hrootAfter, _, hframeAfter⟩ := hsucc
  obtain ⟨_, hsentAfter, _⟩ := hframeAfter
  refine ⟨hdictAfter, hsentAfter, ?_⟩
  unfold State.unpublished at hunpub_acq ⊢
  rw [hrootAfter]
  exact hunpub_acq

/-- The trace invariant, generalized over the starting denotation `d` so the
corrected `Builds.cons` threading can be followed by induction: after `pairs`
the dict denotes their fold, is still an owned temporary, has published no root,
and the caller's sentinel is framed from the start state. -/
theorem builds_success_aux {s₀ sₙ : State} {cf : CallerFrame} {dictObj : ObjId}
    {pairs : List Pair} {d : PyDict}
    (h : Builds cf dictObj s₀ pairs d sₙ) :
    PairsAvoid cf dictObj pairs → dictObj ∈ s₀.temps → cf.sentinel ≠ dictObj →
    cf.framed s₀ s₀ → s₀.unpublished → dictAt s₀.heap dictObj = some d →
    dictAt sₙ.heap dictObj =
      some (pairs.foldl (fun d p => d.insert p.key p.val) d) ∧
    dictObj ∈ sₙ.temps ∧ sₙ.unpublished ∧ cf.framed s₀ sₙ := by
  induction h with
  | nil _hd =>
      intro _havoid hdict _hsent hframe hroot hd₀
      exact ⟨hd₀, hdict, hroot, hframe⟩
  | @cons s s₁ s₂ p rest d hpre heff hrest ih =>
      intro havoid hdict hsent hframe hroot hd₀
      obtain ⟨hsk, hsv, hdk, hdv⟩ := havoid p List.mem_cons_self
      have havoid_rest : PairsAvoid cf dictObj rest :=
        fun q hq => havoid q (List.mem_cons_of_mem p hq)
      have hframe_acq : cf.framed s (acquire s p.keyObj p.valObj) :=
        acquire_framed hpre hframe hsk hsv
      have hframe₁ : cf.framed (acquire s p.keyObj p.valObj) s₁ := by
        obtain ⟨_, hacq, _⟩ := hframe_acq
        refine ⟨hacq, ?_, ?_⟩
        · rw [heff.tempsAfter]
          exact hacq
        · rw [heff.heapAfter]
          exact Heap.preserves_set_ne (acquire s p.keyObj p.valObj).heap
            cf.sentinel dictObj (.dict (d.insert p.key p.val)) hsent
      obtain ⟨hdStep, hrel, hunpub_rel⟩ :=
        dict_set_step_success hpre hd₀ heff hframe hsent hsk hsv hroot
      have hframe_r2 : cf.framed s₁ (release2 s₁ p.keyObj p.valObj) := by
        obtain ⟨_, h₁, _⟩ := hframe₁
        refine ⟨h₁, hrel, ?_⟩
        change s₁.heap.preserves s₁.heap cf.sentinel
        rfl
      have hdict_acq : dictObj ∈ (acquire s p.keyObj p.valObj).temps := by
        change dictObj ∈ p.keyObj :: p.valObj :: s.temps
        exact List.mem_cons_of_mem p.keyObj (List.mem_cons_of_mem p.valObj hdict)
      have hdict₁ : dictObj ∈ s₁.temps := by
        rw [heff.tempsAfter]
        exact hdict_acq
      have hdict_rel : dictObj ∈ (release2 s₁ p.keyObj p.valObj).temps := by
        change dictObj ∈ (s₁.temps.erase p.keyObj).erase p.valObj
        exact (List.mem_erase_of_ne hdv).mpr ((List.mem_erase_of_ne hdk).mpr hdict₁)
      have hih := ih havoid_rest hdict_rel hsent ⟨hrel, hrel, by
        change s₁.heap.preserves s₁.heap cf.sentinel
        rfl⟩ hunpub_rel hdStep
      obtain ⟨hdict₂, htemp₂, hunpub₂, hframe₂⟩ := hih
      refine ⟨?_, htemp₂, hunpub₂, ?_⟩
      · exact hdict₂
      · exact CallerFrame.framed_trans hframe
          (CallerFrame.framed_trans hframe_acq
            (CallerFrame.framed_trans hframe₁
              (CallerFrame.framed_trans hframe_r2 hframe₂)))

/-- The build's success postcondition: the dict denotes the fold of the pairs,
is still an owned temporary, has not been published, and the caller's sentinel
is framed. -/
theorem builds_success {s₀ sₙ : State} {cf : CallerFrame} {dictObj : ObjId}
    {pairs : List Pair}
    (havoid : PairsAvoid cf dictObj pairs)
    (hdictObj : dictObj ∈ s₀.temps) (hdisj : cf.sentinel ≠ dictObj)
    (hframe : cf.framed s₀ s₀) (hroot : s₀.unpublished)
    (hd₀ : dictAt s₀.heap dictObj = some PyDict.empty)
    (h : Builds cf dictObj s₀ pairs PyDict.empty sₙ) :
    dictAt sₙ.heap dictObj =
      some (pairs.foldl (fun d p => d.insert p.key p.val) PyDict.empty) ∧
    dictObj ∈ sₙ.temps ∧ sₙ.unpublished ∧ cf.framed s₀ sₙ :=
  builds_success_aux h havoid hdictObj hdisj hframe hroot hd₀

/-- The whole successful client run: allocation enters the dict as a temporary
with the empty denotation, the trace installs every pair, and commit publishes
exactly the fold as the one root, with the caller's sentinel framed from the
start state. -/
theorem build_success {s₀ s₁ s₂ s₃ : State} {cf : CallerFrame}
    {dictObj root : ObjId} {pairs : List Pair}
    (havoid : PairsAvoid cf dictObj pairs) (hdisj : cf.sentinel ≠ dictObj)
    (apre : AllocPre s₀ dictObj (.dict PyDict.empty))
    (aeff : AllocEffect s₀ s₁ dictObj (.dict PyDict.empty))
    (hframe : cf.framed s₀ s₀) (hroot : s₀.unpublished)
    (hbuild : Builds cf dictObj s₁ pairs PyDict.empty s₂)
    (hcommit : CommitEffect s₂ s₃ cf root
      (.dict (pairs.foldl (fun d p => d.insert p.key p.val) PyDict.empty))) :
    DocumentSuccess s₀ s₃ cf
      (.dict (pairs.foldl (fun d p => d.insert p.key p.val) PyDict.empty)) := by
  have halloc : AllocSuccess s₀ s₁ cf (.dict PyDict.empty) :=
    alloc_success apre aeff hframe hdisj hroot
  obtain ⟨_, _, _, _, _, _, _, _, _, hframe₁⟩ := halloc
  obtain ⟨_, hsent₁, hpres₀₁⟩ := hframe₁
  have hdict₁ : dictObj ∈ s₁.temps := by
    rw [aeff.tempsAfter]
    exact List.mem_cons_self
  have hframe₁' : cf.framed s₁ s₁ := ⟨hsent₁, hsent₁, rfl⟩
  have hunpub₁ : s₁.unpublished := by
    unfold State.unpublished at hroot ⊢
    rw [aeff.rootAfter]
    exact hroot
  have hdict₀ : dictAt s₁.heap dictObj = some PyDict.empty := by
    rw [aeff.heapAfter]
    exact dictAt_append_self s₀.heap dictObj PyDict.empty apre.fresh
  obtain ⟨_, _, _, hframe₁₂⟩ :=
    builds_success havoid hdict₁ hdisj hframe₁' hunpub₁ hdict₀ hbuild
  have hdoc : DocumentSuccess s₂ s₃ cf
      (.dict (pairs.foldl (fun d p => d.insert p.key p.val) PyDict.empty)) :=
    document_success hcommit
  obtain ⟨root', hroot₃, hlook₃, htemps₃, hframes₃, hexc₃, hpres₂₃, hsent₃⟩ := hdoc
  refine ⟨root', hroot₃, hlook₃, htemps₃, hframes₃, hexc₃, ?_, hsent₃⟩
  obtain ⟨_, _, hpres₁₂⟩ := hframe₁₂
  exact Heap.preserves_trans (Heap.preserves_trans hpres₀₁ hpres₁₂) hpres₂₃

/-! ### Failure -/

/-- A failed allocation leaves `MemoryError` active with the heap and temporary
set unchanged; with no frames and no temporaries at the start, the rule at the
root is `DocumentFailure`. -/
theorem alloc_failure_document {s s' : State} {cf : CallerFrame}
    (h : AllocFailure s s' cf) (htemps : s.temps = []) (hframes : s.frames = []) :
    DocumentFailure s s' cf PyErr.memory := by
  obtain ⟨hheap, htemps', hexc, hframes', hroot, hunpub, hframe'⟩ := h
  obtain ⟨hsent, _, _⟩ := hframe'
  refine ⟨?_, ?_, ?_, hexc, ?_, ?_⟩
  · rw [hroot]
    exact hunpub
  · rw [htemps', htemps]
  · rw [hframes', hframes]
  · unfold Heap.preserves
    rw [hheap]
  · rw [htemps']
    exact hsent

/-- A real `PyDict_SetItem` failure (and, with a client-manufactured effect, an
injected one): the frozen `DictSetFailure` holds from the acquired state through
the pair's release, and the normal unwind closes the document with the failure's
exception active. -/
theorem dict_set_failure_document
    {s s' s'' : State} {cf : CallerFrame} {dictObj key val : ObjId}
    {d : PyDict} {k : PyStr} {v : PyValue} {e : PyErr}
    (hd : dictAt s.heap dictObj = some d) (hpre : AcquirePre s key val k v)
    (hsk : cf.sentinel ≠ key) (hsv : cf.sentinel ≠ val)
    (hframe : cf.framed s s) (hroot : s.unpublished)
    (heff : DictSetFailureEffect (acquire s key val) s' e)
    (hunwind : UnwindEffect (release2 s' key val) s'' cf e) :
    DictSetFailure (acquire s key val) (release2 s' key val) cf dictObj key val d k v e ∧
    DocumentFailure (release2 s' key val) s'' cf e := by
  have hacq : cf.sentinel ∉ (acquire s key val).temps := by
    change cf.sentinel ∉ key :: val :: s.temps
    intro hm
    rcases List.mem_cons.mp hm with hk | hm
    · exact hsk hk
    · rcases List.mem_cons.mp hm with hv | hm
      · exact hsv hv
      · obtain ⟨h₁, _, _⟩ := hframe
        exact h₁ hm
  have hframe_acq : cf.framed (acquire s key val) (acquire s key val) :=
    ⟨hacq, hacq, by
      change s.heap.preserves s.heap cf.sentinel
      rfl⟩
  have hunpub_acq : (acquire s key val).unpublished := by
    unfold State.unpublished at hroot ⊢
    exact hroot
  have hdsf : DictSetFailure (acquire s key val) (release2 s' key val) cf
      dictObj key val d k v e :=
    dict_set_failure (acquire_dict_set_pre hpre hd) heff hframe_acq hunpub_acq
  exact ⟨hdsf, unwind_document hunwind⟩

/-- The injected-insertion failure.  `heff` is the client's own
`DictSetFailureEffect`: the injection check raises `MemoryError` instead of
calling `PyDict_SetItem`, so the premise is manufactured by the client and is not
a CPython contract; the conclusion stays conditional on it.  The pair is then
released through the same `release2` cleanup as a failed set, which is why
`dict_set_failure_document` serves both branches.  The dict's denotation is the
partial fold of the completed prefix. -/
theorem injection_failure
    {s₁ sᵢ s' s_final : State} {cf : CallerFrame}
    {dictObj key val : ObjId} {pref : List Pair}
    {k : PyStr} {v : PyValue}
    (havoid : PairsAvoid cf dictObj pref)
    (hdictObj : dictObj ∈ s₁.temps) (hdisj : cf.sentinel ≠ dictObj)
    (hframe : cf.framed s₁ s₁) (hroot : s₁.unpublished)
    (hd₀ : dictAt s₁.heap dictObj = some PyDict.empty)
    (hbuild : Builds cf dictObj s₁ pref PyDict.empty sᵢ)
    (hpre : AcquirePre sᵢ key val k v)
    (hsk : cf.sentinel ≠ key) (hsv : cf.sentinel ≠ val)
    (heff : DictSetFailureEffect (acquire sᵢ key val) s' PyErr.memory)
    (hunwind : UnwindEffect (release2 s' key val) s_final cf PyErr.memory) :
    dictAt (acquire sᵢ key val).heap dictObj =
      some (pref.foldl (fun d p => d.insert p.key p.val) PyDict.empty) ∧
    DocumentFailure (release2 s' key val) s_final cf PyErr.memory := by
  have hbuilds := builds_success havoid hdictObj hdisj hframe hroot hd₀ hbuild
  obtain ⟨hdict, _, hunpubᵢ, hframeᵢ⟩ := hbuilds
  obtain ⟨_, hsentᵢ, _⟩ := hframeᵢ
  have hframeᵢ' : cf.framed sᵢ sᵢ := ⟨hsentᵢ, hsentᵢ, by
    change sᵢ.heap.preserves sᵢ.heap cf.sentinel
    rfl⟩
  obtain ⟨_, hdoc⟩ :=
    dict_set_failure_document hdict hpre hsk hsv hframeᵢ' hunpubᵢ heff hunwind
  exact ⟨hdict, hdoc⟩

/-! ### The control arm: the dict denotation without the reference model

The same fold, read as ordinary `PyDict.insert` over an ordered member list.
Nothing here names `State`, ownership, a heap or a foreign call.

The order of `entries` after a fold is the first-occurrence order of the keys,
and the value found for a key is the value of its last pair.  `lastValue` is
total: a key absent from every pair yields `none`. -/

namespace Control

/-- The entry keys in member order. -/
def keysOf (d : PyDict) : List PyStr := d.entries.map (fun e => e.1)

/-- Membership in an accumulated key list, stated with `decide` so no `BEq`
instance is required beyond the string's `DecidableEq`. -/
def keyMem (k : PyStr) (l : List PyStr) : Bool :=
  l.any (fun k' => decide (k' = k))

theorem keyMem_true_iff (k : PyStr) (l : List PyStr) : keyMem k l = true ↔ k ∈ l := by
  unfold keyMem
  constructor
  · intro h
    obtain ⟨k', hk', hp⟩ := List.any_eq_true.mp h
    exact (of_decide_eq_true hp).symm ▸ hk'
  · intro h
    exact List.any_eq_true.mpr ⟨k, h, by simp⟩

/-- The dict's membership test, as membership among the entry keys. -/
theorem contains_true_iff (d : PyDict) (k : PyStr) :
    d.contains k = true ↔ k ∈ keysOf d := by
  unfold PyDict.contains keysOf
  constructor
  · intro h
    obtain ⟨e, he, hp⟩ := List.any_eq_true.mp h
    exact List.mem_map.mpr ⟨e, he, of_decide_eq_true hp⟩
  · intro h
    obtain ⟨e, he, hk⟩ := List.mem_map.mp h
    exact List.any_eq_true.mpr ⟨e, he, by rw [hk]; simp⟩

/-- The first-occurrence order of the pair keys. -/
def firstKeyOrder (pairs : List Pair) : List PyStr :=
  pairs.foldl (fun acc p => if keyMem p.key acc then acc else acc ++ [p.key]) []

/-- The value of the last pair with the given key; `none` if the key is absent. -/
def lastValue (pairs : List Pair) (k : PyStr) : Option PyValue :=
  pairs.foldl (fun acc p => if k = p.key then some p.val else acc) none

/-- The value a dict's entries give for `k`, if present. -/
def lookupKey (d : PyDict) (k : PyStr) : Option PyValue :=
  (d.entries.find? (fun e => decide (e.1 = k))).map (fun e => e.2)

/-! #### Insertion -/

theorem insert_entries_new {d : PyDict} {k : PyStr} {v : PyValue}
    (h : d.contains k = false) :
    (d.insert k v).entries = d.entries ++ [(k, v)] := by
  simp [PyDict.insert, h]

theorem insert_entries_dup {d : PyDict} {k : PyStr} {v : PyValue}
    (h : d.contains k = true) :
    (d.insert k v).entries =
      d.entries.map (fun e => if e.1 = k then (e.1, v) else e) := by
  simp [PyDict.insert, h]

/-- Insertion of a new key appends it; insertion of an existing key changes no
entry's key. -/
theorem keysOf_insert {d : PyDict} {k : PyStr} {v : PyValue} :
    keysOf (d.insert k v) =
      if d.contains k = true then keysOf d else keysOf d ++ [k] := by
  by_cases hc : d.contains k = true
  · have hfun : ((fun e : PyStr × PyValue => e.1) ∘
          (fun e => if e.1 = k then (e.1, v) else e))
        = fun e : PyStr × PyValue => e.1 := by
      funext e
      by_cases he : e.1 = k <;> simp [he]
    unfold keysOf
    rw [insert_entries_dup hc, if_pos hc, List.map_map, hfun]
  · have hcf : d.contains k = false := Bool.eq_false_iff.mpr hc
    unfold keysOf
    rw [insert_entries_new hcf, if_neg hc]
    simp

/-- Insertion's membership test: the new key is present, and every other key's
membership is the old dict's. -/
theorem insert_contains_iff {d : PyDict} {k k' : PyStr} {v : PyValue} :
    (d.insert k v).contains k' = true ↔ (k' = k ∨ d.contains k' = true) := by
  by_cases hc : d.contains k = true
  · have hkeys : keysOf (d.insert k v) = keysOf d := by
      rw [keysOf_insert, if_pos hc]
    rw [contains_true_iff, hkeys, ← contains_true_iff]
    constructor
    · intro h
      exact Or.inr h
    · rintro (rfl | h)
      · exact hc
      · exact h
  · have hkeys : keysOf (d.insert k v) = keysOf d ++ [k] := by
      rw [keysOf_insert, if_neg hc]
    rw [contains_true_iff, hkeys, List.mem_append, List.mem_singleton,
      ← contains_true_iff]
    exact Or.comm

/-- The predicate for the entry keys is unaffected by the duplicate case's
value replacement, so `find?` over the mapped entries factors through it. -/
theorem find?_entries_insert_dup {d : PyDict} {k k' : PyStr} {v : PyValue}
    (hc : d.contains k = true) :
    (d.entries.map (fun e => if e.1 = k then (e.1, v) else e)).find?
        (fun e => decide (e.1 = k')) =
      (d.entries.find? (fun e => decide (e.1 = k'))).map
        (fun e => if e.1 = k then (e.1, v) else e) := by
  have hpred : ((fun e : PyStr × PyValue => decide (e.1 = k')) ∘
        (fun e => if e.1 = k then (e.1, v) else e))
      = fun e : PyStr × PyValue => decide (e.1 = k') := by
    funext e
    by_cases he : e.1 = k <;> simp [he]
  rw [List.find?_map, hpred]

/-! #### Folded keys and lookup -/

theorem keys_foldl (pairs : List Pair) (d : PyDict) :
    keysOf (pairs.foldl (fun d p => d.insert p.key p.val) d) =
      pairs.foldl (fun acc p =>
        if keyMem p.key acc then acc else acc ++ [p.key]) (keysOf d) := by
  induction pairs generalizing d with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.foldl_cons]
      rw [ih (d.insert p.key p.val), keysOf_insert]
      by_cases hc : d.contains p.key = true
      · rw [if_pos hc]
        have hmem : keyMem p.key (keysOf d) = true :=
          (keyMem_true_iff p.key (keysOf d)).mpr ((contains_true_iff d p.key).mp hc)
        rw [if_pos hmem]
      · have hmem : keyMem p.key (keysOf d) = false := by
          cases hm : keyMem p.key (keysOf d) with
          | false => rfl
          | true =>
              exfalso
              exact absurd ((contains_true_iff d p.key).mpr
                ((keyMem_true_iff p.key (keysOf d)).mp hm)) hc
        rw [if_neg hc, if_neg (by simp [hmem])]

/-- The fold's entry keys are the pair keys' first-occurrence order. -/
theorem foldl_entries_keys (pairs : List Pair) :
    (pairs.foldl (fun d p => d.insert p.key p.val) PyDict.empty).entries.map
        (fun e => e.1) = firstKeyOrder pairs := by
  simpa [keysOf, firstKeyOrder, PyDict.empty] using keys_foldl pairs PyDict.empty

theorem lookupKey_insert_self (d : PyDict) (k : PyStr) (v : PyValue) :
    lookupKey (d.insert k v) k = some v := by
  cases hc : d.contains k with
  | false =>
      unfold lookupKey
      rw [insert_entries_new hc, List.find?_append]
      have hnone : List.find? (fun e : PyStr × PyValue => decide (e.1 = k))
          d.entries = none := by
        rw [List.find?_eq_none]
        intro e he hp
        have hmem : k ∈ keysOf d := List.mem_map.mpr ⟨e, he, of_decide_eq_true hp⟩
        have htrue : d.contains k = true := (contains_true_iff d k).mpr hmem
        rw [htrue] at hc
        exact Bool.noConfusion hc
      rw [hnone]
      simp
  | true =>
      obtain ⟨e₀, hf, hk₀⟩ : ∃ e, d.entries.find?
          (fun e => decide (e.1 = k)) = some e ∧ e.1 = k := by
        obtain ⟨e, he, hk⟩ := List.mem_map.mp ((contains_true_iff d k).mp hc)
        have hsome : (d.entries.find? (fun e => decide (e.1 = k))).isSome :=
          List.find?_isSome.mpr ⟨e, he, by rw [hk]; simp⟩
        obtain ⟨e₀, hf⟩ := Option.isSome_iff_exists.mp hsome
        exact ⟨e₀, hf,
          of_decide_eq_true (List.find?_some
            (p := fun (e : PyStr × PyValue) => decide (e.1 = k)) hf)⟩
      unfold lookupKey
      rw [insert_entries_dup hc, find?_entries_insert_dup hc, hf]
      simp [hk₀]

theorem lookupKey_insert_ne {d : PyDict} {k k' : PyStr} {v : PyValue}
    (hne : k' ≠ k) : lookupKey (d.insert k v) k' = lookupKey d k' := by
  cases hc : d.contains k with
  | false =>
      unfold lookupKey
      rw [insert_entries_new hc, List.find?_append]
      have hsingle : [(k, v)].find? (fun e : PyStr × PyValue =>
          decide (e.1 = k')) = none := by
        have hkk : k ≠ k' := fun h => hne h.symm
        simp [hkk]
      rw [hsingle]
      simp
  | true =>
      unfold lookupKey
      rw [insert_entries_dup hc, find?_entries_insert_dup hc]
      cases hf : d.entries.find? (fun e => decide (e.1 = k')) with
      | none => simp
      | some e =>
          have he : e.1 = k' :=
            of_decide_eq_true (List.find?_some
              (p := fun (e : PyStr × PyValue) => decide (e.1 = k')) hf)
          have hg : (if e.1 = k then (e.1, v) else e) = e :=
            if_neg (fun h => hne (he.symm.trans h))
          simp [hf, hg]

/-- The dictionary lookup after one insertion, as an accumulator update. -/
theorem lookupKey_insert (d : PyDict) (k : PyStr) (v : PyValue) (k' : PyStr) :
    lookupKey (d.insert k v) k' = if k' = k then some v else lookupKey d k' := by
  by_cases hkk : k' = k
  · rw [if_pos hkk, hkk]
    exact lookupKey_insert_self d k v
  · rw [if_neg hkk]
    exact lookupKey_insert_ne hkk

/-- The fold's lookup is the fold of per-pair accumulator updates, so the
last matching pair wins. -/
theorem lookupKey_foldl (pairs : List Pair) (d : PyDict) (k : PyStr) :
    lookupKey (pairs.foldl (fun d p => d.insert p.key p.val) d) k =
      pairs.foldl (fun acc p => if k = p.key then some p.val else acc)
        (lookupKey d k) := by
  induction pairs generalizing d with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.foldl_cons]
      rw [ih (d.insert p.key p.val), lookupKey_insert]

/-- The fold's lookup is the last value for the key. -/
theorem foldl_entries_lookup (pairs : List Pair) (k : PyStr) :
    lookupKey (pairs.foldl (fun d p => d.insert p.key p.val) PyDict.empty) k =
      lastValue pairs k := by
  rw [lookupKey_foldl]
  simp [lastValue, lookupKey, PyDict.empty]

end Control

end Zjson.Python
