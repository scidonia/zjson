/-
Capstone tying the pinned shipped-encoder source branch denotations and the
CPython option/read/snapshot observations.

The structure `ShippedEncoderSourceClosure` records the D1 option-bit reader
refinement, the CPython option-read trace, the snapshot capture/release
semantics, the committed snapshot capacity obligation, the adapter dispatch
mapping, the six capability-gated `NeedsSnapshot` sites, the container
snapshot/release capability ordering and the `encodeDocument` two-pass retry
linkage.

Explicit boundaries and non-claims:

* X3/X4/X5: the CPython 3.12 x86-64 ABI object and container layout, the
  interpreter attribute/call/exception/copy semantics, allocator behavior, and
  the Zig compiler lowering remain external observations; this module does not
  prove them.
* Row 1 remains an explicit statement wall, not a proved theorem, in
  `Encoder.RefinementWalls`: `EncoderFloatBoundary.FloatRendererWall` over
  `ZigFloatSourceFunctions` and `EncoderFloatBoundary.FloatPrimitiveWall` over
  `FloatPrimitiveOps`, together with `EncoderFloatBoundary.floatRealizationGaps`,
  name the missing facts and sources: the Zig 0.17.1
  `lib/zig/std/fmt/float.zig` (sha256
  `f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c`) `render`
  lines 55-80, `formatScientific` lines 195-259 and `binaryToDecimal` lines
  361-496, and the remaining Ryu, opaque-round and short-form residuals behind
  `roundToInteger` and `writeShortFloat`.  The concrete `roundToInteger` source
  realization is proved in `EncoderFloatRealization`, the lowering/ops bridges
  are proved in `EncoderFloatShortResidual`, primitive lowering is discharged
  via `EncoderFloatExternalBoundary`, and the D1 short-form completeness/policy
  claims are refuted by kernel-checked counterexamples.  No wall fact is added
  as a field of `ShippedEncoderSourceClosure`, and
  `shippedEncoder_source_closure` does not assume any of them.
* This is not a `RefinesSource` instance for the whole recursive walk or the
  CPython ABI calls; it composes the pinned branch and snapshot denotations.
* Capability-gate claims follow the `NoNeedsSnapshotContinuation` discipline:
  the six capability-gate fields assume the non-gate observations do not
  themselves return `NeedsSnapshot`, so the direct `NeedsSnapshot` branches are
  the only such returns.
* Temporal and UUID textual formatting is abstract in
  `AdapterTraversalSource`; no byte-level text refinement is claimed.
* `dispatch_eq_dispatchKind_of_adapter` excludes `.numpy`, which the shipped
  source classifies as `.other`.
-/
import Zjson.CPython.AdapterTraversalSource
import Zjson.CPython.ContainerCapabilitySource
import Zjson.CPython.AdapterSource
import Zjson.CPython.AdapterRefinement
import Zjson.CPython.AdapterEntryClosure
import Zjson.CPython.Options
import Zjson.CPython.Refcount
import Zjson.Theory.ZigSubset.Encoder.OptionsSource
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.Theory.ZigSubset.Encoder.Obligations
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatBoundary

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

open Zjson.Theory.ZigSubset.Encoder

theorem shippedEncoder_newPin_shapes :
    encodeAdapterSha256.length = 64 ∧
    encodeAdapterAtSha256.length = 64 ∧
    encodeUuidAtSha256.length = 64 ∧
    encodeEnumAtSha256.length = 64 ∧
    encodeDataclassAtSha256.length = 64 ∧
    dateTimeHasTzSha256.length = 64 ∧
    encodeDataclassMembersAtSha256.length = 64 ∧
    valueMayRunPythonSha256.length = 64 ∧
    snapshotNeededArraySha256.length = 64 ∧
    snapshotNeededDictSha256.length = 64 ∧
    encodeArrayAtSha256.length = 64 ∧
    encodeDictAtSha256.length = 64 ∧
    encodeArrayNestedSha256.length = 64 ∧
    encodeDictNestedSha256.length = 64 ∧
    writeValueCursorSha256.length = 64 ∧
    writeItemCursorSha256.length = 64 ∧
    encodeValueSha256.length = 64 ∧
    uuidKeyBodySha256.length = 64 ∧
    enumKeyBodySha256.length = 64 := by
  decide

/-- The shipped encoder source closure predicate.  The fields tie the pinned
source branch denotations, the D1 option-bit reader, the CPython option-read
trace, snapshot retain/release semantics, adapter dispatch mapping and retry
linkage.  The CPython 3.12 x86-64 ABI, interpreter call semantics and Zig
compiler lowering are external (X3/X4/X5); the float renderer row remains an
explicit statement wall in `Encoder.RefinementWalls`, stated unproved as
`EncoderFloatBoundary.FloatRendererWall`/`FloatPrimitiveWall` with the missing
Zig 0.17.1 `lib/zig/std/fmt/float.zig` sha256
`f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c` scientific
slices and the remaining Ryu, opaque-round and short-form residuals named in
`EncoderFloatBoundary.floatRealizationGaps`; concrete `roundToInteger` is
proved in `EncoderFloatRealization`, lowering/ops bridges are proved, primitive
lowering is discharged via `EncoderFloatExternalBoundary`, and the D1
short-form completeness/policy claims are refuted by kernel-checked
counterexamples.  No wall fact is added as a field
of `ShippedEncoderSourceClosure`, and `shippedEncoder_source_closure` does not
assume it.  No `RefinesSource` instance for
the whole recursive walk is claimed. -/
structure ShippedEncoderSourceClosure : Prop where
  optionBits : ∀ bits : Nat,
    (SourceOptions.fromBits bits).toModel =
      Zjson.Python.Dumps.Options.ofBits bits
  optionReader : ∀ r : OptionRead,
    (match r.arg? with
     | none => optionFromObjectTrace r = .error .pyFailure
     | some a =>
         match optionFromObjectTrace r with
         | .ok o => optionFromObjectModel a = .ok o.toModel
         | .error e =>
             e = .unsupportedType "Invalid opts" ∧
               optionFromObjectModel a = .error (.unsupportedType "Invalid opts"))
  snapshotCapture : ∀ (h : Heap) (items : List ObjId) (mallocOk : Bool),
    match snapshotRefsSource h items mallocOk with
    | .ok (snap, h') =>
        (items = [] ∧ snap.items = none ∧ snap.count = 0 ∧ h' = h) ∨
          (items ≠ [] ∧ snap.items = some items ∧ snap.count = items.length ∧
            h' = h.retainAll items)
    | .error err => err = .noMemory
  snapshotRelease : ∀ (h : Heap) (items : List ObjId) (x : ObjId),
    (releaseRefsSource (h.retainAll items)
        { items := some items, count := items.length }).lookup x =
      h.lookup x ∧
    releaseRefsSource h { items := none, count := 0 } = h
  snapshotCapacity :
    Zjson.Theory.ZigSubset.Encoder.SnapshotTarget
      Zjson.Theory.ZigSubset.Encoder.snapshotOp
  adapterDispatchRefines : ∀ (g : AdapterGraph) (cfg : DumpsConfig)
      (o : ObjId) (a : AdapterObj) (name : String) (obs : AdapterAtObs)
      (k : AdapterKind),
    (g.py.heap.lookup o).isSome = false →
    g.adapter? o = some a → a ≠ .numpy →
    adapterKindOf a = some k → obs.adapterKind = .ok k →
    obs.defaultPresent = cfg.defaultPresent →
    (k = .other → a = .unsupported name ∧ obs.offenderName = name) →
    dispatch g cfg o = dispatchKind cfg k name
  adapterGateGuard : ∀ o : AdapterAtObs,
    o.NoNeedsSnapshotContinuation →
    encodeAdapterAtSource o = .error .needsSnapshot → o.pythonCapable = false
  allSiteGatesGuard :
    (∀ o : UuidAtObs, o.NoNeedsSnapshotContinuation →
      encodeUuidAtSource o = .error .needsSnapshot → o.pythonCapable = false) ∧
    (∀ o : EnumAtObs, o.NoNeedsSnapshotContinuation →
      encodeEnumAtSource o = .error .needsSnapshot → o.pythonCapable = false) ∧
    (∀ o : AdapterAtObs, o.NoNeedsSnapshotContinuation →
      encodeAdapterAtSource o = .error .needsSnapshot → o.pythonCapable = false) ∧
    (∀ o : UuidKeyBodyObs, o.NoNeedsSnapshotContinuation →
      uuidKeyBodySource o = .error .needsSnapshot → o.pythonCapable = false) ∧
    (∀ o : EnumKeyBodyObs, o.NoNeedsSnapshotContinuation →
      enumKeyBodySource o = .error .needsSnapshot → o.pythonCapable = false) ∧
    (∀ o : KeyBodyObs, o.NoNeedsSnapshotContinuation →
      keyBodySource o = .error .needsSnapshot → o.pythonCapable = false)
  arraySnapshotCapability :
    (∀ o : ArrayAtObs,
      (encodeArrayAtSource false o).snapshotTaken = false ∧
      (encodeArrayAtSource false o).releaseInvoked = false ∧
      (encodeArrayAtSource false o).bodySelection = .original) ∧
    (∀ o : ArrayAtObs,
      (encodeArrayAtSource true o).snapshotAttempted = true →
        o.snapshotNeeded = true)
  dictSnapshotCapability :
    (∀ o : DictAtObs,
      (encodeDictAtSource false o).snapshotTaken = false ∧
      (encodeDictAtSource false o).decrefInvoked = false ∧
      (encodeDictAtSource false o).bodySelection = .original) ∧
    (∀ o : DictAtObs,
      (encodeDictAtSource true o).snapshotAttempted = true →
      (encodeDictAtSource true o).snapshotTaken = false →
        o.copyResult = none ∧
          (encodeDictAtSource true o).result = .error .pyFailure)
  retryLinkage : ∀ (optsFlags ownerPresent : Bool) (ctx : DocCtxSource)
      (run : DocCtxSource → Bool → Except SourceError Unit),
    NoNeedsSnapshotWhenCapable run →
    run ctx optsFlags = .error .needsSnapshot →
    ctx.pythonCapable = false →
    encodeDocumentSource optsFlags ownerPresent ctx run =
      let ctx1 := docRetryReset ownerPresent ctx
      match run ctx1 optsFlags with
      | .ok () => .ok ctx1
      | .error err2 => .error err2 ctx1

private theorem arraySnapshotAttempted_imp_needed (o : ArrayAtObs)
    (h : (encodeArrayAtSource true o).snapshotAttempted = true) :
    o.snapshotNeeded = true := by
  by_cases hs : o.snapshotNeeded = true
  · exact hs
  · have hfalse : o.snapshotNeeded = false := by
      cases hsn : o.snapshotNeeded with
      | false => rfl
      | true => exact absurd hsn hs
    cases hr : o.reserveResult with
    | error e => simp [encodeArrayAtSource, hr] at h
    | ok u =>
        cases u
        cases hb : o.beginResult with
        | error e => simp [encodeArrayAtSource, hr, hb] at h
        | ok u =>
            cases u
            simp [encodeArrayAtSource, hr, hb, hfalse] at h

private theorem dictSnapshotAttempted_imp_copy (o : DictAtObs)
    (hatt : (encodeDictAtSource true o).snapshotAttempted = true)
    (htake : (encodeDictAtSource true o).snapshotTaken = false) :
    o.copyResult = none ∧ (encodeDictAtSource true o).result = .error .pyFailure := by
  cases hneed : o.snapshotNeeded with
  | false =>
      cases hres : o.reserveResult with
      | error e => simp [encodeDictAtSource, hneed, hres] at hatt
      | ok u =>
          cases u
          simp [encodeDictAtSource, hneed, hres] at hatt
  | true =>
      cases hcopy : o.copyResult with
      | none =>
          simp [encodeDictAtSource, hneed, hcopy]
      | some n =>
          cases hres : o.reserveResult with
          | error e => simp [encodeDictAtSource, hneed, hcopy, hres] at htake
          | ok u =>
              cases u
              simp [encodeDictAtSource, hneed, hcopy, hres] at htake

theorem shippedEncoder_source_closure : ShippedEncoderSourceClosure where
  optionBits := sourceOptions_fromBits_refines
  optionReader := optionFromObjectTrace_source_refines
  snapshotCapture := snapshotRefs_source_denotation
  snapshotRelease := releaseRefs_source_denotation
  snapshotCapacity := snapshotTarget_holds
  adapterDispatchRefines := by
    intro g cfg o a name obs k hn ha hnp hkind hobs hdef hother
    exact dispatch_eq_dispatchKind_of_adapter g cfg o a k name hn ha hnp hkind
      (fun hk => (hother hk).1)
  adapterGateGuard := adapterAtNeedsSnapshot_imp_not_capable
  allSiteGatesGuard := allCapabilityGatesGuardNeedsSnapshot
  arraySnapshotCapability := by
    constructor
    · intro o
      have h := encodeArrayAt_capable_false_no_snapshot o
      exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    · exact arraySnapshotAttempted_imp_needed
  dictSnapshotCapability := by
    constructor
    · intro o
      exact encodeDictAt_capable_false_no_copy o
    · exact dictSnapshotAttempted_imp_copy
  retryLinkage := encodeDocument_retry_linkage

theorem shippedEncoder_option_fromBits_refinement (bits : Nat) :
    (SourceOptions.fromBits bits).toModel =
      Zjson.Python.Dumps.Options.ofBits bits :=
  sourceOptions_fromBits_refines bits

theorem witness_shippedEncoder_closure :
    let r : OptionRead :=
      { present := true, isNone := false, exactLong := true, fastPath := true,
        tag := 0, firstDigit := 65, errorOccurred := false, overflow := 0,
        value := 65 }
    r.arg? = some (.positiveLow 65) ∧
    optionFromObjectTrace r = .ok (SourceOptions.fromBits 65) ∧
    optionFromObjectModel (.positiveLow 65) =
      .ok (Zjson.Python.Dumps.Options.ofBits 65) ∧
    let dateObs : AdapterAtObs :=
      { adapterKind := .ok .date, dateTimeTz := false, pythonCapable := true,
        offenderName := "Thing", dateOutcome := .ok (), datetimeOutcome := .ok (),
        timeOutcome := .ok (), uuidOutcome := .ok (), enumOutcome := .ok (),
        dataclassFieldsPresent := true, dataclassOutcome := .ok (),
        defaultPresent := false, defaultDepth := 0, defaultCallResult := none,
        defaultResultOutcome := .ok () }
    dateObs.NoNeedsSnapshotContinuation ∧
    encodeAdapterAtSource dateObs = .ok () ∧
    encodeAdapterAtSource { dateObs with adapterKind := .ok .datetime, dateTimeTz := true, pythonCapable := false } = .error .needsSnapshot ∧
    let arrayObs : ArrayAtObs :=
      { modeOptions := false, indent2 := false, count := 0, firstIsLong := false,
        reserveResult := .ok (), beginResult := .ok (), snapshotNeeded := true,
        snapshotResult := .ok 4,
        writeIndented := fun _ => .ok (), localLoop := fun _ => .ok (),
        shortLoop := fun _ => .ok (), endArray := fun _ => .ok () }
    (encodeArrayAtSource true arrayObs).snapshotTaken = true ∧
    (encodeArrayAtSource true arrayObs).bodySelection = .snapshot ∧
    (encodeArrayAtSource true arrayObs).bodyCalled = true ∧
    let dictObs : DictAtObs :=
      { modeOptions := false, sortKeys := false, nonStrKeys := false,
        indent2 := false, used := 0, snapshotNeeded := true, copyResult := some 1,
        reserveResult := .ok (), optionsBody := fun _ => .ok (),
        plainBody := fun _ => .ok () }
    (encodeDictAtSource false dictObs).snapshotTaken = false ∧
    (encodeDictAtSource false dictObs).decrefInvoked = false ∧
    (encodeDictAtSource false dictObs).bodySelection = .original ∧
    let ctx : DocCtxSource :=
      { pythonCapable := false, offenderOwned := false, offender := none,
        defaultDepth := 0, releasedRefs := [], deinitCount := 0,
        guardResetCount := 0, ownerSetCount := 0 }
    let run : DocCtxSource → Bool → Except SourceError Unit :=
      fun c _ => if c.pythonCapable then .ok () else .error .needsSnapshot
    encodeDocumentSource true false ctx run =
      .ok { pythonCapable := true, offenderOwned := false, offender := none,
            defaultDepth := 0, releasedRefs := [], deinitCount := 1,
            guardResetCount := 1, ownerSetCount := 0 } := by
  simp [OptionRead.arg?, optionFromObjectTrace, optionFromObjectModel,
    AdapterAtObs.NoNeedsSnapshotContinuation, NoNeedsSnapshotContinuation,
    encodeAdapterAtSource, encodeArrayAtSource, encodeDictAtSource,
    encodeDocumentSource, docRetryReset]

#print axioms arraySnapshotAttempted_imp_needed
#print axioms dictSnapshotAttempted_imp_copy
#print axioms shippedEncoder_newPin_shapes
#print axioms shippedEncoder_source_closure
#print axioms shippedEncoder_option_fromBits_refinement
#print axioms witness_shippedEncoder_closure

end Zjson.CPython
