/-
Source-level denotation for `resolveSlotOffset` in
`python/src/zigolean_json_ext.zig`.

The slice is pinned by exact text and SHA-256 digest.  The model follows the
source MRO walk in order: missing MRO or non-positive size, tuple-item failure,
`PyType_GetDict` failure with its `PyErr_Clear`, the per-iteration `defer`
`Py_DecRef` on every acquired base dictionary, `PyDict_GetItemWithError` with
the found/not-found error-clear branches, and the descriptor checks in source
order (non-null `ob_type`, exact `PyMemberDescr_Type`, optional `d_type`
subtype compatibility, member pointer, `T_OBJECT_EX` member type and zero
flags, offset at least `@sizeOf(PyObject)`, checked addition with
`@sizeOf(usize)`, and the `tp_basicsize` bound).  Raw descriptor/member reads
and the CPython 3.12 x86-64 `PyObject`/pointer sizes are explicit layout
observations; the release obligation proves every acquired base dictionary is
released by the loop-body defer on every exit path.

`Encoder.Checks` verifies the pinned source anchor and digest shape.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.CPython.Layout

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.CPython

/-! ## Pinned source slice -/

/-- Exact text of `resolveSlotOffset`
(`python/src/zigolean_json_ext.zig:2234-2276`),
sha256 `84ac99bfb640f2b11a455f7462cfb249b82297f794a15ce76132df6a09ecbe0b`. -/
def resolveSlotOffsetSourceText : String :=
  "fn resolveSlotOffset(ty: *PyTypeObject, name: *PyObject) ?usize {\n" ++
  "    const mro = ty.tp_mro orelse return null;\n" ++
  "    const n = PyTuple_Size(mro);\n" ++
  "    if (n <= 0) return null;\n" ++
  "    var i: isize = 0;\n" ++
  "    while (i < n) : (i += 1) {\n" ++
  "        const base_obj = PyTuple_GetItem(mro, i) orelse return null;\n" ++
  "        const base: *PyTypeObject = @ptrCast(@alignCast(base_obj));\n" ++
  "        const base_dict = PyType_GetDict(base) orelse {\n" ++
  "            PyErr_Clear();\n" ++
  "            return null;\n" ++
  "        };\n" ++
  "        defer Py_DecRef(base_dict);\n" ++
  "        const found = PyDict_GetItemWithError(base_dict, name);\n" ++
  "        if (found) |descr| {\n" ++
  "            if (PyErr_Occurred() != null) {\n" ++
  "                PyErr_Clear();\n" ++
  "                return null;\n" ++
  "            }\n" ++
  "            const descr_type = descr.ob_type orelse return null;\n" ++
  "            if (!typeIs(descr_type, @ptrCast(&PyMemberDescr_Type))) return null;\n" ++
  "            // Only CPython's exact descriptor type carries the member layout.\n" ++
  "            // CPython 3.12 PyDescrObject: PyObject_HEAD, d_type, d_name,\n" ++
  "            // d_qualname; PyMemberDescrObject keeps `d_member` after them.\n" ++
  "            const raw: [*]const u8 = @ptrCast(descr); if (@as(*align(1) const ?*anyopaque, @ptrCast(raw + 16)).*) |dt| { if (PyType_IsSubtype(ty, @ptrCast(@alignCast(dt))) == 0) return null; }\n" ++
  "            const member_ptr = @as(*align(1) const ?*anyopaque, @ptrCast(raw + 40)).* orelse return null;\n" ++
  "            const mem: [*]const u8 = @ptrCast(@alignCast(member_ptr));\n" ++
  "            const member_type = @as(*align(1) const c_int, @ptrCast(mem + 8)).*;\n" ++
  "            const offset = @as(*align(1) const isize, @ptrCast(mem + 16)).*;\n" ++
  "            const flags = @as(*align(1) const c_int, @ptrCast(mem + 24)).*;\n" ++
  "            if (member_type != 16 or flags != 0) return null;\n" ++
  "            if (offset < @sizeOf(PyObject)) return null;\n" ++
  "            const end = std.math.add(usize, @intCast(offset), @sizeOf(usize)) catch return null;\n" ++
  "            if (end > @as(usize, @intCast(ty.tp_basicsize))) return null;\n" ++
  "            return @intCast(offset);\n" ++
  "        }\n" ++
  "        if (PyErr_Occurred() != null) {\n" ++
  "            PyErr_Clear();\n" ++
  "            return null;\n" ++
  "        }\n" ++
  "    }\n" ++
  "    return null;\n" ++
  "}\n"

def resolveSlotOffsetSha256 : String :=
  "84ac99bfb640f2b11a455f7462cfb249b82297f794a15ce76132df6a09ecbe0b"

theorem resolveSlotOffset_pin_shape :
    resolveSlotOffsetSha256.length = 64 := by decide

/-! ## Model -/

/-- `@sizeOf(PyObject)` on the pinned CPython 3.12 x86-64 layout. -/
def slotPyObjectSize : Nat := 16

/-- `@sizeOf(usize)` on the pinned CPython 3.12 x86-64 layout. -/
def slotUsizeSize : Nat := 8

/-- One MRO-iteration observation: tuple lookup, base-dict acquisition and
identity, dictionary lookup and pending-error bit, and the raw descriptor and
member fields read after a hit. -/
structure SlotEntryObs where
  tupleItemPresent : Bool
  dictAcquired : Bool
  dictId : Nat
  found : Bool
  errorAfterLookup : Bool
  descrTypePresent : Bool
  exactMemberDescr : Bool
  dTypePresent : Bool
  subtypeOk : Bool
  memberPtrPresent : Bool
  memberType : Int
  offset : Int
  flags : Int
  addOk : Bool
  tpBasicsize : Nat
deriving Repr, DecidableEq

/-- Abstract observations for `resolveSlotOffset`. -/
structure SlotObs where
  mroPresent : Bool
  mroSize : Int
  entryAt : Nat → SlotEntryObs

/-- One iteration's control decision after all pure checks. -/
inductive SlotAction
  | stopNone (clears : Nat)
  | stopSome (off : Nat) (clears : Nat)
  | next
deriving Repr, DecidableEq

/-- The source's descriptor checks after a found descriptor with no pending
error.  Every check is a pure read that returns `null` on failure; their
conjunction is the acceptance predicate. -/
def slotEntryAccept (b : SlotEntryObs) : Bool :=
  b.descrTypePresent && b.exactMemberDescr &&
    (!b.dTypePresent || b.subtypeOk) && b.memberPtrPresent &&
    (b.memberType == (16 : Int)) && (b.flags == (0 : Int)) &&
    decide ((slotPyObjectSize : Int) ≤ b.offset) && b.addOk &&
    decide (b.offset.toNat + slotUsizeSize ≤ b.tpBasicsize)

/-- The source's per-iteration branch order. -/
def slotAction (b : SlotEntryObs) : SlotAction :=
  if b.tupleItemPresent = false then .stopNone 0
  else if b.dictAcquired = false then .stopNone 1
  else if b.found = false then
    if b.errorAfterLookup then .stopNone 1 else .next
  else if b.errorAfterLookup then .stopNone 1
  else if slotEntryAccept b then .stopSome b.offset.toNat 0
  else .stopNone 0

/-- Observable outcome of `resolveSlotOffset`, including the per-iteration
deferred base-dictionary releases and error clears. -/
structure SlotOutcome where
  result : Option Nat
  resolvedEntry : Option SlotEntryObs
  iterations : Nat
  dictAcquired : List Nat
  dictReleased : List Nat
  errorClears : Nat
deriving Repr, DecidableEq

private def slotNoneOutcome : SlotOutcome :=
  { result := none, resolvedEntry := none, iterations := 0,
    dictAcquired := [], dictReleased := [], errorClears := 0 }

/-- One MRO iteration: register the loop-body defer when a base dict is
acquired, run the source branch, and release before returning or continuing. -/
def slotResolveEntry (b : SlotEntryObs) (rest : SlotOutcome) : SlotOutcome :=
  let held : List Nat := if b.tupleItemPresent && b.dictAcquired then [b.dictId] else []
  match slotAction b with
  | .stopNone clears =>
      { result := none, resolvedEntry := none, iterations := 1,
        dictAcquired := held, dictReleased := held, errorClears := clears }
  | .stopSome off clears =>
      { result := some off, resolvedEntry := some b, iterations := 1,
        dictAcquired := held, dictReleased := held, errorClears := clears }
  | .next =>
      { result := rest.result, resolvedEntry := rest.resolvedEntry,
        iterations := 1 + rest.iterations,
        dictAcquired := b.dictId :: rest.dictAcquired,
        dictReleased := b.dictId :: rest.dictReleased,
        errorClears := rest.errorClears }

/-- The MRO loop over the tuple indices in order. -/
def resolveSlotLoop (o : SlotObs) : List Nat → SlotOutcome
  | [] => slotNoneOutcome
  | i :: rest => slotResolveEntry (o.entryAt i) (resolveSlotLoop o rest)

/-- Exact branch model of `resolveSlotOffset`. -/
def resolveSlotOffsetSource (o : SlotObs) : SlotOutcome :=
  if o.mroPresent = false then slotNoneOutcome
  else if o.mroSize ≤ 0 then slotNoneOutcome
  else resolveSlotLoop o (List.range o.mroSize.toNat)

theorem resolveSlotOffset_source_denotation (o : SlotObs) :
    resolveSlotOffsetSource o =
      (if o.mroPresent = false then slotNoneOutcome
       else if o.mroSize ≤ 0 then slotNoneOutcome
       else resolveSlotLoop o (List.range o.mroSize.toNat)) := by
  rfl

/-! ## Action characterization and release obligation -/

private theorem slotAction_eq_stopSome {b : SlotEntryObs} {off clears : Nat}
    (h : slotAction b = .stopSome off clears) :
    b.tupleItemPresent = true ∧ b.dictAcquired = true ∧ b.found = true ∧
      b.errorAfterLookup = false ∧ slotEntryAccept b = true ∧
      off = b.offset.toNat ∧ clears = 0 := by
  unfold slotAction at h
  repeat (first | split at h | simp_all)

private theorem slotAction_eq_next {b : SlotEntryObs}
    (h : slotAction b = .next) :
    b.tupleItemPresent = true ∧ b.dictAcquired = true ∧ b.found = false ∧
      b.errorAfterLookup = false := by
  unfold slotAction at h
  repeat (first | split at h | simp_all)

private theorem slotResolveEntry_stopSome_resolved
    (b : SlotEntryObs) (rest : SlotOutcome) (off clears : Nat)
    (h : slotAction b = .stopSome off clears) :
    (slotResolveEntry b rest).resolvedEntry = some b := by
  unfold slotResolveEntry
  rw [h]

private theorem slotResolveEntry_next_resolved
    (b : SlotEntryObs) (rest : SlotOutcome)
    (h : slotAction b = .next) :
    (slotResolveEntry b rest).resolvedEntry = rest.resolvedEntry := by
  unfold slotResolveEntry
  rw [h]

private theorem slotResolveEntry_releases (b : SlotEntryObs) (rest : SlotOutcome)
    (hrest : rest.dictReleased = rest.dictAcquired) :
    (slotResolveEntry b rest).dictReleased = (slotResolveEntry b rest).dictAcquired := by
  unfold slotResolveEntry
  cases h : slotAction b with
  | stopNone clears => simp
  | stopSome off clears => simp
  | next => simp [hrest]

private theorem resolveSlotLoop_releases (o : SlotObs) :
    ∀ l : List Nat,
      (resolveSlotLoop o l).dictReleased = (resolveSlotLoop o l).dictAcquired := by
  intro l
  induction l with
  | nil => simp [resolveSlotLoop, slotNoneOutcome]
  | cons i rest ih =>
      simp only [resolveSlotLoop]
      exact slotResolveEntry_releases (o.entryAt i) (resolveSlotLoop o rest) ih

/-- Every acquired base dictionary is released by the loop-body defer on every
exit path of `resolveSlotOffset`. -/
theorem resolveSlotOffset_releases (o : SlotObs) :
    (resolveSlotOffsetSource o).dictReleased =
      (resolveSlotOffsetSource o).dictAcquired := by
  unfold resolveSlotOffsetSource
  by_cases h1 : o.mroPresent = false
  · simp [h1, slotNoneOutcome]
  · by_cases h2 : o.mroSize ≤ 0
    · simp [h1, h2, slotNoneOutcome]
    · simp [h1, h2, resolveSlotLoop_releases]

/-! ## Successful resolution obligation -/

private theorem resolveSlotLoop_result_some (o : SlotObs) :
    ∀ (l : List Nat) (off : Nat),
      (resolveSlotLoop o l).result = some off →
        ∃ b : SlotEntryObs,
          (resolveSlotLoop o l).resolvedEntry = some b ∧
          b.found = true ∧ b.errorAfterLookup = false ∧
          slotEntryAccept b = true ∧ off = b.offset.toNat := by
  intro l
  induction l with
  | nil =>
      intro off h
      simp [resolveSlotLoop, slotNoneOutcome] at h
  | cons i rest ih =>
      intro off h
      simp only [resolveSlotLoop] at h
      let b := o.entryAt i
      change (slotResolveEntry b (resolveSlotLoop o rest)).result = some off at h
      unfold slotResolveEntry at h
      cases ha : slotAction b with
      | stopNone clears => simp [ha] at h
      | stopSome off' clears =>
          simp [ha] at h
          have hspec := slotAction_eq_stopSome ha
          refine ⟨b, ?_, hspec.2.2.1, hspec.2.2.2.1,
            hspec.2.2.2.2.1, ?_⟩
          · exact slotResolveEntry_stopSome_resolved b (resolveSlotLoop o rest) off' clears ha
          · rw [← h]
            exact hspec.2.2.2.2.2.1
      | next =>
          simp [ha] at h
          obtain ⟨b', hb', hf, he, hac, ho⟩ := ih off h
          refine ⟨b', ?_, hf, he, hac, ho⟩
          change (slotResolveEntry b (resolveSlotLoop o rest)).resolvedEntry = some b'
          rw [slotResolveEntry_next_resolved b (resolveSlotLoop o rest) ha]
          exact hb'

/-- A successful resolution returns a field offset whose descriptor passed
every source check: exact `T_OBJECT_EX` member descriptor, subtype-compatible
owning type when `d_type` is present, zero flags, offset at least
`@sizeOf(PyObject)`, no addition overflow, and `offset + @sizeOf(usize)`
within `tp_basicsize`. -/
theorem resolveSlotOffset_success (o : SlotObs) (off : Nat)
    (h : (resolveSlotOffsetSource o).result = some off) :
    ∃ b : SlotEntryObs,
      (resolveSlotOffsetSource o).resolvedEntry = some b ∧
      b.found = true ∧ b.errorAfterLookup = false ∧
      slotEntryAccept b = true ∧ off = b.offset.toNat := by
  unfold resolveSlotOffsetSource at h ⊢
  by_cases h1 : o.mroPresent = false
  · simp [h1, slotNoneOutcome] at h
  · by_cases h2 : o.mroSize ≤ 0
    · simp [h1, h2, slotNoneOutcome] at h
    · simp only [h1, h2, if_false] at h ⊢
      exact resolveSlotLoop_result_some o (List.range o.mroSize.toNat) off h

/-! ## Non-vacuity witnesses -/

private def slotEntryGood : SlotEntryObs :=
  { tupleItemPresent := true, dictAcquired := true, dictId := 20,
    found := true, errorAfterLookup := false, descrTypePresent := true,
    exactMemberDescr := true, dTypePresent := true, subtypeOk := true,
    memberPtrPresent := true, memberType := 16, offset := 24, flags := 0,
    addOk := true, tpBasicsize := 48 }

private def slotEntryMiss : SlotEntryObs :=
  { tupleItemPresent := true, dictAcquired := true, dictId := 10,
    found := false, errorAfterLookup := false, descrTypePresent := false,
    exactMemberDescr := false, dTypePresent := false, subtypeOk := false,
    memberPtrPresent := false, memberType := 0, offset := 0, flags := 0,
    addOk := true, tpBasicsize := 48 }

private def slotEntryBadFlags : SlotEntryObs :=
  { slotEntryGood with dictId := 20, flags := 1 }

private def slotEntryLookupError : SlotEntryObs :=
  { slotEntryMiss with dictId := 30, errorAfterLookup := true }

private def slotEntryLowOffset : SlotEntryObs :=
  { slotEntryGood with offset := 8 }

private def slotEntryTooLarge : SlotEntryObs :=
  { slotEntryGood with offset := 40, tpBasicsize := 40 }

private def slotEntrySubtypeFail : SlotEntryObs :=
  { slotEntryGood with subtypeOk := false }

private theorem slot_range_two : List.range 2 = [0, 1] := by decide

theorem witness_resolveSlotOffset :
    let good : SlotObs :=
      { mroPresent := true, mroSize := 2,
        entryAt := fun i => if i = 0 then slotEntryMiss else slotEntryGood }
    let badFlags : SlotObs :=
      { good with entryAt := fun i => if i = 0 then slotEntryMiss else slotEntryBadFlags }
    let lookupErr : SlotObs :=
      { good with entryAt := fun i => if i = 0 then slotEntryLookupError else slotEntryGood }
    let lowOffset : SlotObs :=
      { good with entryAt := fun i => if i = 0 then slotEntryMiss else slotEntryLowOffset }
    let tooLarge : SlotObs :=
      { good with entryAt := fun i => if i = 0 then slotEntryMiss else slotEntryTooLarge }
    let subtypeFail : SlotObs :=
      { good with entryAt := fun i => if i = 0 then slotEntryMiss else slotEntrySubtypeFail }
    let noMro : SlotObs := { good with mroPresent := false }
    (resolveSlotOffsetSource good).result = some 24 ∧
      (resolveSlotOffsetSource good).resolvedEntry.isSome = true ∧
      (resolveSlotOffsetSource good).iterations = 2 ∧
      (resolveSlotOffsetSource good).dictAcquired = [10, 20] ∧
      (resolveSlotOffsetSource good).dictReleased = [10, 20] ∧
      (resolveSlotOffsetSource good).errorClears = 0 ∧
      (resolveSlotOffsetSource badFlags).result = none ∧
      (resolveSlotOffsetSource badFlags).dictReleased = [10, 20] ∧
      (resolveSlotOffsetSource lookupErr).result = none ∧
      (resolveSlotOffsetSource lookupErr).errorClears = 1 ∧
      (resolveSlotOffsetSource lookupErr).dictReleased = [30] ∧
      (resolveSlotOffsetSource lowOffset).result = none ∧
      (resolveSlotOffsetSource tooLarge).result = none ∧
      (resolveSlotOffsetSource subtypeFail).result = none ∧
      (resolveSlotOffsetSource noMro).result = none ∧
      (resolveSlotOffsetSource noMro).iterations = 0 ∧
      (resolveSlotOffsetSource noMro).dictReleased = [] := by
  simp [resolveSlotOffsetSource, resolveSlotLoop, slotResolveEntry, slotAction,
    slotEntryAccept, slotEntryGood, slotEntryMiss, slotEntryBadFlags,
    slotEntryLookupError, slotEntryLowOffset, slotEntryTooLarge,
    slotEntrySubtypeFail, slot_range_two, slotPyObjectSize, slotUsizeSize,
    slotNoneOutcome]

#print axioms resolveSlotOffset_pin_shape
#print axioms resolveSlotOffset_source_denotation
#print axioms resolveSlotOffset_releases
#print axioms resolveSlotOffset_success
#print axioms witness_resolveSlotOffset

end Zjson.Theory.ZigSubset.Encoder
