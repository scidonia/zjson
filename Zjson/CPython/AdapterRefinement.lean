/-
Source-level CPython adapter and snapshot refinement for the shipped `dumps`
boundary.

Three pieces are proved here:

* The option argument decoder (`optionFromObject`, `zigolean_json_ext.zig:1419-1450`)
  as a pure branch model over the source read outcomes: `None` and the zero and
  positive-overflow cases yield zero bits, a positive exact `int` yields its low
  digit bits, and a negative or non-`int` argument raises the `Invalid opts`
  refusal.  Accepted bits reach `Options.fromBits`, whose D1 refinement is
  `sourceOptions_fromBits_refines` in `Encoder.OptionsSource`; the remaining
  CPython object/type/error inspection remains the external function-level
  ABI boundary stated in this module, not a row in `Encoder.RefinementWalls`.
* The adapter container snapshot capture/release (`snapshotRefs` /
  `releaseRefs`, `zigolean_json_ext.zig:3033-3052`) as concrete retain/release
  operations over M1 `Mem` satisfying `Relation.SnapshotSpec`,
  `Obligations.SnapshotReleaseSpec`, and `Obligations.SnapshotTarget`.  Both
  source slices are pinned by exact text/digest, with source-level loop
  denotations for zero-count capture, size-overflow/allocator refusal, copied
  occurrence retention, and release round-trip over the CPython `Heap`.
* The same per-occurrence reference accounting over the CPython `Heap`
  (`Heap.incRef` / `Heap.decRef`) with a lookup formula for capture and its
  inverse on release.  The `snapshotRefs` and `releaseRefs` slices are pinned
  by exact text and SHA-256 digest, with source loop denotations for the
  zero-count, overflow, allocator-outcome, copied-list, and release cases.

This is a refinement of the pure models over stated read outcomes and memory
operations, not a semantics of the CPython interpreter (X4) or the Zig compiler
(X3).  The `optionFromObject` source slice is pinned by its exact text and
SHA-256 digest, and the branch trace over the observed CPython reads
(`OptionRead.arg?`/`optionFromObjectTrace`) proves the source branch order and
its refinement to the D1 option model.  The CPython object reads, exception
setting, interpreter overflow call and pending-exception return remain the
external function-level ABI boundary stated in this module, not a row in
`Encoder.RefinementWalls`; `Encoder.Checks` verifies
the source pin anchors, including the pinned `snapshotRefs`/`releaseRefs`
slices.
-/
import Zjson.CPython.Options
import Zjson.CPython.Refcount
import Zjson.Theory.ZigSubset.Encoder.OptionsSource
import Zjson.Theory.ZigSubset.Encoder.Obligations
import Zjson.Theory.ZigSubset.Encoder.Relation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

open Zjson.Theory.ZigSubset.Encoder

/-! ## Adapter option decoding -/

/-- Exact text of `optionFromObject` (`python/src/zigolean_json_ext.zig:1419-1450`),
sha256 `06afe391d06461829ae25784719787db39aa1a253e463ea7ebe40fd63ee1da42`. -/
def optionFromObjectSourceText : String :=
  "fn optionFromObject(obj: ?*PyObject) ?json_encode.Options {\n" ++
  "    const o = obj orelse return .{};\n" ++
  "    if (o == &_Py_NoneStruct) return .{};\n" ++
  "    if (!isType(o, @ptrCast(&PyLong_Type))) {\n" ++
  "        PyErr_SetString(PyExc_TypeError, \"Invalid opts\");\n" ++
  "        return null;\n" ++
  "    }\n" ++
  "    var bits: u64 = 0;\n" ++
  "    if (long_fast_path) {\n" ++
  "        const tag = longTag(o);\n" ++
  "        const sign = tag & 3;\n" ++
  "        if (sign == 2) {\n" ++
  "            PyErr_SetString(PyExc_TypeError, \"Invalid opts\");\n" ++
  "            return null;\n" ++
  "        }\n" ++
  "        if (sign == 0) {\n" ++
  "            // The implemented flags are all below 2^30, so the first digit\n" ++
  "            // holds every bit this decoder consults.\n" ++
  "            bits = longDigits(o)[0];\n" ++
  "        }\n" ++
  "    } else {\n" ++
  "        var overflow: c_int = 0;\n" ++
  "        const value = PyLong_AsLongLongAndOverflow(o, &overflow);\n" ++
  "        if (PyErr_Occurred() != null) return null;\n" ++
  "        if (overflow < 0 or (overflow == 0 and value < 0)) {\n" ++
  "            PyErr_SetString(PyExc_TypeError, \"Invalid opts\");\n" ++
  "            return null;\n" ++
  "        }\n" ++
  "        if (overflow == 0) bits = @bitCast(@as(i64, value));\n" ++
  "    }\n" ++
  "    return json_encode.Options.fromBits(bits);\n" ++
  "}\n"

def optionFromObjectSha256 : String :=
  "06afe391d06461829ae25784719787db39aa1a253e463ea7ebe40fd63ee1da42"

theorem optionFromObject_pin_shape : optionFromObjectSha256.length = 64 := by decide

/-- The CPython reads and interpreter-call outcomes the source
`optionFromObject` branches on, as an abstract observation.  The fields are
read only on the branch that consults them; in the accepted slow branch
(`overflow == 0`, nonnegative `value`) the source `@bitCast(@as(i64, value))`
is the nonnegative value's `Int.toNat` low word. -/
structure OptionRead where
  present : Bool
  isNone : Bool
  exactLong : Bool
  fastPath : Bool
  tag : Nat
  firstDigit : Nat
  errorOccurred : Bool
  overflow : Int
  value : Int
deriving DecidableEq, Repr

/-- The source read outcome of `optionFromObject`'s CPython argument inspection:
absent/None, an exact integer classified by its tagged layout or interpreter
result, or a non-integer object.  `positiveOverflow` is the interpreter slow
path's `overflow > 0`, which leaves the low-bit accumulator at zero. -/
inductive OptionArg where
  | none
  | zeroInt
  | positiveLow (bits : Nat)
  | negativeInt
  | nonInt
  | positiveOverflow
deriving DecidableEq, Repr

/-- The modeled source branch decisions: `None`, zero and positive overflow
return the zero bit word; a positive exact integer supplies its low bits; a
negative or non-integer object sets `Invalid opts`.  The interpreter-error
return (`PyErr_Occurred() != null`) and the CPython type/layout reads are
outside this abstract argument model; they are the CPython ABI boundary stated
in this module, not rows in `Encoder.RefinementWalls`. -/
def optionFromObjectSource : OptionArg → Except String SourceOptions
  | .none => .ok (SourceOptions.fromBits 0)
  | .zeroInt => .ok (SourceOptions.fromBits 0)
  | .positiveLow bits => .ok (SourceOptions.fromBits bits)
  | .negativeInt => .error "Invalid opts"
  | .nonInt => .error "Invalid opts"
  | .positiveOverflow => .ok (SourceOptions.fromBits 0)

/-- The D1 model of the same argument: the option bit word or the adapter's
`unsupportedType "Invalid opts"` refusal. -/
def optionFromObjectModel :
    OptionArg → Except Zjson.Python.Dumps.DumpsError Zjson.Python.Dumps.Options
  | .none => .ok (Zjson.Python.Dumps.Options.ofBits 0)
  | .zeroInt => .ok (Zjson.Python.Dumps.Options.ofBits 0)
  | .positiveLow bits => .ok (Zjson.Python.Dumps.Options.ofBits bits)
  | .negativeInt => .error (.unsupportedType "Invalid opts")
  | .nonInt => .error (.unsupportedType "Invalid opts")
  | .positiveOverflow => .ok (Zjson.Python.Dumps.Options.ofBits 0)

/-- Every accepted source branch produces the D1 option record, and every
refusal produces the `Invalid opts` model refusal. -/
theorem optionFromObject_source_refines (a : OptionArg) :
    match optionFromObjectSource a with
    | .ok o => optionFromObjectModel a = .ok o.toModel
    | .error msg => optionFromObjectModel a = .error (.unsupportedType msg) := by
  cases a with
  | none =>
      simp only [optionFromObjectSource, optionFromObjectModel]
      exact congrArg Except.ok (sourceOptions_fromBits_refines 0).symm
  | zeroInt =>
      simp only [optionFromObjectSource, optionFromObjectModel]
      exact congrArg Except.ok (sourceOptions_fromBits_refines 0).symm
  | positiveLow bits =>
      simp only [optionFromObjectSource, optionFromObjectModel]
      exact congrArg Except.ok (sourceOptions_fromBits_refines bits).symm
  | negativeInt =>
      simp only [optionFromObjectSource, optionFromObjectModel]
  | nonInt =>
      simp only [optionFromObjectSource, optionFromObjectModel]
  | positiveOverflow =>
      simp only [optionFromObjectSource, optionFromObjectModel]
      exact congrArg Except.ok (sourceOptions_fromBits_refines 0).symm

/-- The source `optionFromObject` branch tree over an observed CPython read
set, in source order: absent/None return zero bits, a non-`long` object and a
negative or negative-overflow value refuse `Invalid opts`, a tagged positive
value contributes its first digit, a tagged zero or other tag contributes zero
bits, an interpreter error exits with the generic `PyFailure`, and a
nonnegative in-range slow value contributes its low word; positive overflow
leaves the accumulator at zero. -/
def OptionRead.arg? (r : OptionRead) : Option OptionArg :=
  if !r.present then some .none
  else if r.isNone then some .none
  else if !r.exactLong then some .nonInt
  else if r.fastPath then
    let sign := r.tag &&& 3
    if sign = 2 then some .negativeInt
    else if sign = 0 then some (.positiveLow r.firstDigit)
    else some .zeroInt
  else
    if r.errorOccurred then none
    else if r.overflow < 0 ∨ (r.overflow = 0 ∧ r.value < 0) then some .negativeInt
    else if r.overflow = 0 then some (.positiveLow r.value.toNat)
    else some .positiveOverflow

/-- The source branch tree's direct outcome: accepted bits reach
`SourceOptions.fromBits`, a refusal raises the `unsupportedType "Invalid opts"`
error, and the interpreter-error return is `.pyFailure`. -/
def optionFromObjectTrace (r : OptionRead) : Except SourceError SourceOptions :=
  match r.arg? with
  | none => .error .pyFailure
  | some .none => .ok (SourceOptions.fromBits 0)
  | some .zeroInt => .ok (SourceOptions.fromBits 0)
  | some (.positiveLow bits) => .ok (SourceOptions.fromBits bits)
  | some .negativeInt => .error (.unsupportedType "Invalid opts")
  | some .nonInt => .error (.unsupportedType "Invalid opts")
  | some .positiveOverflow => .ok (SourceOptions.fromBits 0)

/-- Every non-`OptionArg` slow-path outcome of the source branch tree is the
`PyFailure` pending-interpreter-exception return. -/
theorem optionFromObjectTrace_arg? (r : OptionRead) :
    match r.arg? with
    | none => optionFromObjectTrace r = .error .pyFailure
    | some a =>
        match optionFromObjectSource a with
        | .ok o => optionFromObjectTrace r = .ok o
        | .error _ => optionFromObjectTrace r = .error (.unsupportedType "Invalid opts") := by
  cases h : r.arg? with
  | none => simp [optionFromObjectTrace, h]
  | some a =>
      cases a <;> simp [optionFromObjectTrace, h, optionFromObjectSource]

/-- The pinned source branch tree refines the D1 option model: accepted bits
match `Options.ofBits`, refusals match `.unsupportedType "Invalid opts"`, and
the only other outcome is the pending-exception `.pyFailure` recorded as a
wall. -/
theorem optionFromObjectTrace_source_refines (r : OptionRead) :
    match r.arg? with
    | none => optionFromObjectTrace r = .error .pyFailure
    | some a =>
        match optionFromObjectTrace r with
        | .ok o => optionFromObjectModel a = .ok o.toModel
        | .error e =>
            e = .unsupportedType "Invalid opts" ∧
              optionFromObjectModel a = .error (.unsupportedType "Invalid opts") := by
  have htrace := optionFromObjectTrace_arg? r
  cases harg : r.arg? with
  | none =>
      simpa [harg] using htrace
  | some a =>
      rw [harg] at htrace
      have hsrc := optionFromObject_source_refines a
      cases hso : optionFromObjectSource a with
      | ok o =>
          have htr : optionFromObjectTrace r = .ok o := by
            simpa [hso] using htrace
          have hm : optionFromObjectModel a = .ok o.toModel := by
            simpa [hso] using hsrc
          simp [htr, hm]
      | error msg =>
          have htr : optionFromObjectTrace r = .error (.unsupportedType "Invalid opts") := by
            simpa [hso] using htrace
          have hmsg : msg = "Invalid opts" := by
            cases a with
            | negativeInt => simpa [optionFromObjectSource] using hso.symm
            | nonInt => simpa [optionFromObjectSource] using hso.symm
            | none => simp [optionFromObjectSource] at hso
            | zeroInt => simp [optionFromObjectSource] at hso
            | positiveLow bits => simp [optionFromObjectSource] at hso
            | positiveOverflow => simp [optionFromObjectSource] at hso
          have hm : optionFromObjectModel a =
              .error (.unsupportedType "Invalid opts") := by
            simpa [hso, hmsg] using hsrc
          simp [htr, hm]

/-- The option decoder instantiated in the committed obligation vocabulary for
the accepted-bit fragment only: the committed input type is `Option Nat`, so
this instance cannot exercise `.invalidOpts`.  The refusal correspondence is
the separate `optionFromObject_source_refines` theorem above. -/
def adapterOptionDecode : Option Nat → AdapterOptionResult
  | none => .bits 0
  | some bits => .bits bits

def adapterOptionModel : Option Nat → Except Zjson.Python.Dumps.DumpsError SourceOptions
  | none => .ok (SourceOptions.fromBits 0)
  | some bits => .ok (SourceOptions.fromBits bits)

theorem adapterOptionObligation_holds :
    AdapterOptionObligation adapterOptionDecode adapterOptionModel := by
  intro input
  cases input with
  | none => rfl
  | some bits => rfl

/-- The source accepting branches and refusal at closed witnesses. -/
theorem witness_optionFromObject_bits :
    optionFromObjectSource .none = .ok (SourceOptions.fromBits 0) ∧
    optionFromObjectSource (.positiveLow 65) = .ok (SourceOptions.fromBits 65) ∧
    (SourceOptions.fromBits 65).indent2 = true ∧
    (SourceOptions.fromBits 65).strictInteger = true ∧
    optionFromObjectSource .negativeInt = .error "Invalid opts" ∧
    optionFromObjectSource .nonInt = .error "Invalid opts" ∧
    optionFromObjectModel .negativeInt = .error (.unsupportedType "Invalid opts") := by
  refine ⟨rfl, rfl, by decide, by decide, rfl, rfl, rfl⟩

/-! ## CPython heap snapshot accounting -/

/-- Retain every member occurrence in order: `snapshotRefs` calls `incRefFast`
once per copied list index; the CPython 3.12 immortal/saturating raw-word
lowering of `incRefFast`/`decRefFast` is pinned and proved in
`CPython.EncoderRefcountSource`. -/
def Heap.retainAll (h : Heap) : List ObjId → Heap
  | [] => h
  | o :: os => (h.incRef o).retainAll os

/-- Release every member occurrence in order: `releaseRefs` calls `decRefFast`
once per copied list index. -/
def Heap.releaseAll (h : Heap) : List ObjId → Heap
  | [] => h
  | o :: os => (h.decRef o).releaseAll os

/-! ## Snapshot source pins and array-loop denotation -/

/-- Exact text of `snapshotRefs` (`python/src/zigolean_json_ext.zig:3033-3044`),
sha256 `b318e2527adf673bac65287a9b1ac9a46a3b56dd91435c0074fac7ed8ca7b104`. -/
def snapshotRefsSourceText : String :=
  "fn snapshotRefs(items: [*]*PyObject, count: usize) EncodeFailure!RefSnapshot {\n" ++
  "    if (count == 0) return .{};\n" ++
  "    const bytes = std.math.mul(usize, count, @sizeOf(*PyObject)) catch return error.NoMemory;\n" ++
  "    const raw = malloc(bytes) orelse return error.NoMemory;\n" ++
  "    const copy: [*]*PyObject = @ptrCast(@alignCast(raw));\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i < count) : (i += 1) {\n" ++
  "        copy[i] = items[i];\n" ++
  "        incRefFast(items[i]);\n" ++
  "    }\n" ++
  "    return .{ .items = copy, .count = count };\n" ++
  "}\n"

def snapshotRefsSha256 : String :=
  "b318e2527adf673bac65287a9b1ac9a46a3b56dd91435c0074fac7ed8ca7b104"

/-- Exact text of `releaseRefs` (`python/src/zigolean_json_ext.zig:3046-3052`),
sha256 `81d45518a8904883ea6b8229f4c3709f86b793346d181b359f466ab0f2bb9e42`. -/
def releaseRefsSourceText : String :=
  "fn releaseRefs(snap: RefSnapshot) void {\n" ++
  "    if (snap.items) |items| {\n" ++
  "        var i: usize = 0;\n" ++
  "        while (i < snap.count) : (i += 1) decRefFast(items[i]);\n" ++
  "        free(@ptrCast(items));\n" ++
  "    }\n" ++
  "}\n"

def releaseRefsSha256 : String :=
  "81d45518a8904883ea6b8229f4c3709f86b793346d181b359f466ab0f2bb9e42"

theorem snapshot_sources_pin_shape :
    snapshotRefsSha256.length = 64 ∧ releaseRefsSha256.length = 64 := by
  decide

/-- The source snapshot record: the copied member array, absent for count zero. -/
structure RefSnapshotSource where
  items : Option (List ObjId)
  count : Nat

/-- The source `snapshotRefs` loop over an abstract pointer-array read: zero
count returns the empty snapshot; a nonempty array checks `count * 8` overflow
and the allocator outcome, then copies every occurrence and retains it once. -/
def snapshotRefsSource (h : Heap) (items : List ObjId) (mallocOk : Bool) :
    Except SourceError (RefSnapshotSource × Heap) :=
  match items with
  | [] => .ok ({ items := none, count := 0 }, h)
  | _ :: _ =>
      if 2 ^ 64 ≤ items.length * 8 then .error .noMemory
      else if !mallocOk then .error .noMemory
      else .ok ({ items := some items, count := items.length }, h.retainAll items)

/-- The source `releaseRefs` loop over the snapshot array: the loop bound is
`snap.count`, so exactly that many initial copied occurrences are released; a
snapshot produced by `snapshotRefs` has `count = items.length`. -/
def releaseRefsSource (h : Heap) (snap : RefSnapshotSource) : Heap :=
  match snap.items with
  | none => h
  | some items => h.releaseAll (items.take snap.count)

/-- Every successful source capture copies exactly the input occurrence list and
retains each occurrence; every refusal is `NoMemory`. -/
theorem snapshotRefs_source_denotation (h : Heap) (items : List ObjId)
    (mallocOk : Bool) :
    match snapshotRefsSource h items mallocOk with
    | .ok (snap, h') =>
        (items = [] ∧ snap.items = none ∧ snap.count = 0 ∧ h' = h) ∨
          (items ≠ [] ∧ snap.items = some items ∧ snap.count = items.length ∧
            h' = h.retainAll items)
    | .error err => err = .noMemory := by
  unfold snapshotRefsSource
  cases items with
  | nil => simp
  | cons o rest =>
      cases mallocOk <;> by_cases hov : 2 ^ 64 ≤ (rest.length + 1) * 8 <;>
        simp [hov]

/-- Capture raises each live member's observed count by its number of
occurrences in the list. -/
theorem Heap.lookup_retainAll (h : Heap) (members : List ObjId) (x : ObjId) :
    (Heap.retainAll h members).lookup x =
      (h.lookup x).map (fun e =>
        { e with refcnt := e.refcnt + countRef x members }) := by
  induction members generalizing h with
  | nil => simp [Heap.retainAll, countRef]
  | cons o os ih =>
      simp only [Heap.retainAll]
      rw [ih (h.incRef o)]
      rw [Heap.incRef, Heap.lookup_modify_as]
      cases hl : h.lookup x with
      | none => rfl
      | some e =>
          rcases e with ⟨obj, refcnt, immortal⟩
          simp only [Option.map_some, Option.some.injEq]
          by_cases hxo : x = o
          · have hox : o = x := hxo.symm
            simp only [if_pos hxo, countRef, hox, if_true]
            congr 1
            omega
          · have hox : ¬ (o = x) := fun hh => hxo hh.symm
            simp only [if_neg hxo, countRef, hox, if_false]
            congr 1
            omega

/-- Release lowers each live member's observed count by its number of
occurrences in the list. -/
theorem Heap.lookup_releaseAll (h : Heap) (members : List ObjId) (x : ObjId) :
    (Heap.releaseAll h members).lookup x =
      (h.lookup x).map (fun e =>
        { e with refcnt := e.refcnt - countRef x members }) := by
  induction members generalizing h with
  | nil => simp [Heap.releaseAll, countRef]
  | cons o os ih =>
      simp only [Heap.releaseAll]
      rw [ih (h.decRef o)]
      rw [Heap.decRef, Heap.lookup_modify_as]
      cases hl : h.lookup x with
      | none => rfl
      | some e =>
          rcases e with ⟨obj, refcnt, immortal⟩
          simp only [Option.map_some, Option.some.injEq]
          by_cases hxo : x = o
          · have hox : o = x := hxo.symm
            simp only [if_pos hxo, countRef, hox, if_true, Nat.sub_sub]
          · have hox : ¬ (o = x) := fun hh => hxo hh.symm
            simp only [if_neg hxo, countRef, hox, if_false]
            congr 1
            omega

/-- Capture followed by release leaves every lookup unchanged. -/
theorem Heap.snapshot_lookup_roundtrip (h : Heap) (members : List ObjId)
    (x : ObjId) :
    (Heap.releaseAll (Heap.retainAll h members) members).lookup x = h.lookup x := by
  rw [Heap.lookup_releaseAll, Heap.lookup_retainAll]
  cases hl : h.lookup x with
  | none => rfl
  | some e =>
      rcases e with ⟨obj, refcnt, immortal⟩
      simp only [Option.map_some, Option.some.injEq]
      congr 1
      simp [Nat.add_sub_cancel]

/-- A released successful capture restores every live object's observed count
to its pre-capture value, and a zero-count snapshot leaves the heap unchanged. -/
theorem releaseRefs_source_denotation (h : Heap) (items : List ObjId) (x : ObjId) :
    (releaseRefsSource (h.retainAll items)
        { items := some items, count := items.length }).lookup x =
      h.lookup x ∧
    releaseRefsSource h { items := none, count := 0 } = h := by
  constructor
  · unfold releaseRefsSource
    simp only [List.take_length]
    exact Heap.snapshot_lookup_roundtrip h items x
  · rfl

theorem witness_heap_snapshot_duplicate :
    countRef 0 [0, 1, 0] = 2 ∧
      (Heap.retainAll [ (0, { obj := .none, refcnt := 1, immortal := false }) ] [0, 1, 0]).lookup 0 =
        some { obj := .none, refcnt := 3, immortal := false } := by
  constructor
  · decide
  · simp [Heap.retainAll, Heap.incRef, Heap.modify, Heap.lookup]

end Zjson.CPython

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Core (AllocId)
open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## M1 memory snapshot retain/release -/

/-- Retain one occurrence of an allocation: a live cell's reference count
increases by one and every other field is preserved. -/
def snapshotRetainId (m : Mem) (id : AllocId) : Option Mem :=
  match m.cells id with
  | none => none
  | some c => some (m.setCell id { c with refs := c.refs + 1 })

/-- Release one occurrence of an allocation: a live cell with a positive count
decreases by one. -/
def snapshotReleaseId (m : Mem) (id : AllocId) : Option Mem :=
  match m.cells id with
  | none => none
  | some c =>
      if c.refs = 0 then none
      else some (m.setCell id { c with refs := c.refs - 1 })

def snapshotRetainAll (m : Mem) : List AllocId → Option Mem
  | [] => some m
  | id :: rest =>
      match snapshotRetainId m id with
      | none => none
      | some m1 => snapshotRetainAll m1 rest

def snapshotReleaseAll (m : Mem) : List AllocId → Option Mem
  | [] => some m
  | id :: rest =>
      match snapshotReleaseId m id with
      | none => none
      | some m1 => snapshotReleaseAll m1 rest

theorem snapshotRetainId_shape {m m' : Mem} {id : AllocId}
    (h : snapshotRetainId m id = some m') :
    ∃ c, m.cells id = some c ∧
      m' = m.setCell id { c with refs := c.refs + 1 } := by
  unfold snapshotRetainId at h
  cases hc : m.cells id with
  | none =>
      rw [hc] at h
      cases h
  | some c =>
      rw [hc] at h
      exact ⟨c, rfl, (Option.some.inj h).symm⟩

theorem snapshotRetainId_cells_other {m m' : Mem} {id j : AllocId}
    (hj : j ≠ id) (h : snapshotRetainId m id = some m') :
    m'.cells j = m.cells j := by
  obtain ⟨c, hc, hm'⟩ := snapshotRetainId_shape h
  rw [hm']
  simp [Mem.setCell, hj]

theorem snapshotReleaseId_shape {m m' : Mem} {id : AllocId}
    (h : snapshotReleaseId m id = some m') :
    ∃ c, m.cells id = some c ∧ c.refs ≠ 0 ∧
      m' = m.setCell id { c with refs := c.refs - 1 } := by
  unfold snapshotReleaseId at h
  cases hc : m.cells id with
  | none =>
      rw [hc] at h
      cases h
  | some c =>
      rw [hc] at h
      dsimp only at h
      by_cases hzero : c.refs = 0
      · rw [if_pos hzero] at h
        cases h
      · rw [if_neg hzero] at h
        exact ⟨c, rfl, hzero, (Option.some.inj h).symm⟩

theorem snapshotReleaseId_cells_other {m m' : Mem} {id j : AllocId}
    (hj : j ≠ id) (h : snapshotReleaseId m id = some m') :
    m'.cells j = m.cells j := by
  obtain ⟨c, hc, _, hm'⟩ := snapshotReleaseId_shape h
  rw [hm']
  simp [Mem.setCell, hj]

/-- The retained memory cell formula for every identity. -/
theorem snapshotRetainAll_cells (m : Mem) (members : List AllocId) {m' : Mem}
    (h : snapshotRetainAll m members = some m') (id : AllocId) :
    match m.cells id with
    | none => m'.cells id = none
    | some c =>
        ∃ c', m'.cells id = some c' ∧
          c'.refs = c.refs + countRef id members ∧
          c'.gen = c.gen ∧ c'.extent = c.extent ∧ c'.owner = c.owner := by
  induction members generalizing m m' with
  | nil =>
      have hsome : some m = some m' := by
        simpa [snapshotRetainAll] using h
      have hm' : m' = m := (Option.some.inj hsome).symm
      subst m'
      cases hc : m.cells id with
      | none => simp [hc]
      | some c =>
          dsimp only
          refine ⟨c, rfl, ?_, rfl, rfl, rfl⟩
          simp [countRef]
  | cons a rest ih =>
      simp only [snapshotRetainAll] at h
      cases ha : snapshotRetainId m a with
      | none =>
          rw [ha] at h
          cases h
      | some m1 =>
          rw [ha] at h
          obtain ⟨c1, hc1, hm1⟩ := snapshotRetainId_shape ha
          by_cases hid : id = a
          · subst id
            have hcell1 : (m.setCell a { c1 with refs := c1.refs + 1 }).cells a =
                some { c1 with refs := c1.refs + 1 } := by
              simp [Mem.setCell]
            rw [hm1] at h
            have hres := ih (m.setCell a { c1 with refs := c1.refs + 1 }) h
            rw [hcell1] at hres
            obtain ⟨c2, hc2, hrefs, hgen, hext, hown⟩ := hres
            rw [hc1]
            dsimp only
            refine ⟨c2, hc2, ?_, hgen, hext, hown⟩
            rw [hrefs]
            simp only [countRef, if_true]
            omega
          · have hcnt : countRef id (a :: rest) = countRef id rest := by
              have hne : ¬ (a = id) := fun hh => hid hh.symm
              simp [countRef, hne]
            have hother := snapshotRetainId_cells_other (m := m) (m' := m1)
              (id := a) (j := id) hid ha
            rw [hcnt, ← hother]
            exact ih m1 h

/-- The released memory cell formula for every live identity under the
occurrence-count bound. -/
theorem snapshotReleaseAll_cells (m : Mem) (members : List AllocId) {m' : Mem}
    (h : snapshotReleaseAll m members = some m') (id : AllocId) :
    match m.cells id with
    | none => m'.cells id = none
    | some c =>
        countRef id members ≤ c.refs →
        ∃ c', m'.cells id = some c' ∧
          c'.refs = c.refs - countRef id members ∧
          c'.gen = c.gen ∧ c'.extent = c.extent ∧ c'.owner = c.owner := by
  induction members generalizing m m' with
  | nil =>
      have hsome : some m = some m' := by
        simpa [snapshotReleaseAll] using h
      have hm' : m' = m := (Option.some.inj hsome).symm
      subst m'
      cases hc : m.cells id with
      | none => simp [hc]
      | some c =>
          dsimp only
          intro hcount
          refine ⟨c, rfl, ?_, rfl, rfl, rfl⟩
          simp [countRef]
  | cons a rest ih =>
      simp only [snapshotReleaseAll] at h
      cases ha : snapshotReleaseId m a with
      | none =>
          rw [ha] at h
          cases h
      | some m1 =>
          rw [ha] at h
          obtain ⟨ca, hca, _, hm1⟩ := snapshotReleaseId_shape ha
          by_cases hid : id = a
          · subst id
            cases hc : m.cells a with
            | none =>
                rw [hc] at hca
                cases hca
            | some c =>
                have hceq : c = ca := Option.some.inj (hc.symm.trans hca)
                subst hceq
                dsimp only
                have hm1cell : m1.cells a = some { c with refs := c.refs - 1 } := by
                  rw [hm1]
                  simp [Mem.setCell]
                have hcnt : countRef a (a :: rest) = 1 + countRef a rest := by
                  simp [countRef]
                have hres := ih m1 h
                rw [hm1cell] at hres
                dsimp only at hres
                have hpre : countRef a (a :: rest) ≤ c.refs → countRef a rest ≤ c.refs - 1 := by
                  intro hcount
                  rw [hcnt] at hcount
                  omega
                intro hcount
                obtain ⟨c', hc', hrefs, hgen, hext, hown⟩ := hres (hpre hcount)
                refine ⟨c', hc', ?_, hgen, hext, hown⟩
                rw [hrefs, hcnt]
                have hcount' := hpre hcount
                omega
          · have hcnt : countRef id (a :: rest) = countRef id rest := by
              have hne : ¬ (a = id) := fun hh => hid hh.symm
              simp [countRef, hne]
            have hother := snapshotReleaseId_cells_other (m := m) (m' := m1)
              (id := a) (j := id) hid ha
            have hres := ih m1 h
            rw [hother] at hres
            rw [hcnt]
            exact hres

/-- Positive occurrence count is membership in the member list. -/
theorem countRef_pos_iff_mem (id : AllocId) (members : List AllocId) :
    0 < countRef id members ↔ id ∈ members := by
  induction members with
  | nil => simp [countRef]
  | cons a rest ih =>
      by_cases hid : id = a
      · subst id
        simp only [countRef, if_true, List.mem_cons, true_or, iff_true]
        omega
      · have hne : ¬ (a = id) := fun hh => hid hh.symm
        simp [countRef, hid, hne, ih]

/-- A successful retain leaves every member identity live in the input. -/
theorem snapshotRetainAll_mem_cell (m : Mem) (members : List AllocId)
    {m' : Mem} (h : snapshotRetainAll m members = some m') :
    ∀ id ∈ members, ∃ c, m.cells id = some c := by
  induction members generalizing m m' with
  | nil => intro id hid; cases hid
  | cons a rest ih =>
      simp only [snapshotRetainAll] at h
      cases ha : snapshotRetainId m a with
      | none =>
          rw [ha] at h
          cases h
      | some m1 =>
          rw [ha] at h
          obtain ⟨c1, hc1, _⟩ := snapshotRetainId_shape ha
          intro id hid
          rcases List.mem_cons.mp hid with rfl | hmem
          · exact ⟨c1, hc1⟩
          · obtain ⟨c2, hc2⟩ := ih m1 h id hmem
            by_cases hidA : id = a
            · subst id
              exact ⟨c1, hc1⟩
            · have hother := snapshotRetainId_cells_other (m := m) (m' := m1)
                (id := a) (j := id) hidA ha
              rw [hother] at hc2
              exact ⟨c2, hc2⟩

/-- The concrete snapshot operation: capture all member occurrences, then
release all of them. -/
def snapshotOp (m : Mem) (members : List AllocId) : Option (Mem × Mem) :=
  match snapshotRetainAll m members with
  | none => none
  | some m1 =>
      match snapshotReleaseAll m1 members with
      | none => none
      | some m2 => some (m1, m2)

/-- The concrete M1 snapshot pair satisfies the committed capture and release
specifications. -/
theorem snapshotTarget_holds : SnapshotTarget snapshotOp := by
  intro m members m1 m2 h
  unfold snapshotOp at h
  cases hret : snapshotRetainAll m members with
  | none =>
      rw [hret] at h
      dsimp only at h
      cases h
  | some m1' =>
      rw [hret] at h
      dsimp only at h
      cases hrel : snapshotReleaseAll m1' members with
      | none =>
          rw [hrel] at h
          dsimp only at h
          cases h
      | some m2' =>
          rw [hrel] at h
          dsimp only at h
          have hp : (m1', m2') = (m1, m2) := Option.some.inj h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          constructor
          · refine { retained := ?_ }
            intro id hpos
            have hmem := (countRef_pos_iff_mem id members).mp hpos
            obtain ⟨c0, hc0⟩ := snapshotRetainAll_mem_cell m members hret id hmem
            have hcells := snapshotRetainAll_cells m members hret id
            rw [hc0] at hcells
            obtain ⟨c1, hc1, hrefs, hgen, hext, hown⟩ := hcells
            exact ⟨c0, c1, hc0, hc1, hown, hrefs, hext, hgen⟩
          · refine { released := ?_ }
            intro id hpos
            have hmem := (countRef_pos_iff_mem id members).mp hpos
            obtain ⟨c0, hc0⟩ := snapshotRetainAll_mem_cell m members hret id hmem
            have hcells := snapshotRetainAll_cells m members hret id
            rw [hc0] at hcells
            obtain ⟨c1, hc1, hrefs, hgen, hext, hown⟩ := hcells
            have hcount : countRef id members ≤ c1.refs := by
              rw [hrefs]
              omega
            have hrelcells := snapshotReleaseAll_cells m1' members hrel id
            rw [hc1] at hrelcells
            dsimp only at hrelcells
            obtain ⟨c2, hc2, hrefs2, hgen2, hext2, hown2⟩ := hrelcells hcount
            exact ⟨c1, c2, hc1, hc2, hown2, hcount, hrefs2, hext2, hgen2⟩

#print axioms Zjson.CPython.optionFromObject_pin_shape
#print axioms Zjson.CPython.optionFromObjectTrace_arg?
#print axioms Zjson.CPython.optionFromObjectTrace_source_refines
#print axioms Zjson.CPython.optionFromObject_source_refines
#print axioms Zjson.CPython.adapterOptionObligation_holds
#print axioms Zjson.CPython.witness_optionFromObject_bits
#print axioms Zjson.CPython.snapshot_sources_pin_shape
#print axioms Zjson.CPython.snapshotRefs_source_denotation
#print axioms Zjson.CPython.releaseRefs_source_denotation
#print axioms Zjson.CPython.Heap.lookup_retainAll
#print axioms Zjson.CPython.Heap.lookup_releaseAll
#print axioms Zjson.CPython.Heap.snapshot_lookup_roundtrip
#print axioms Zjson.CPython.witness_heap_snapshot_duplicate
#print axioms snapshotRetainId_shape
#print axioms snapshotRetainId_cells_other
#print axioms snapshotReleaseId_shape
#print axioms snapshotReleaseId_cells_other
#print axioms snapshotRetainAll_cells
#print axioms snapshotReleaseAll_cells
#print axioms countRef_pos_iff_mem
#print axioms snapshotRetainAll_mem_cell
#print axioms snapshotTarget_holds

end Zjson.Theory.ZigSubset.Encoder
