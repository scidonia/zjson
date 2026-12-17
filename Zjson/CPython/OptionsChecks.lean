/-
Closed witnesses, exclusion witnesses and the axiom census for C6's options and
adapter semantics.  The proofs are kernel-checked terms (`rfl`, `decide`, small
derivations or named theorems); none is an axiom and none delegates a decision
to compiled code.
-/
import Zjson.CPython.Options

set_option autoImplicit false

open LeanLLVM.JSON
open ByteString

namespace Zjson.CPython

/-! ### W1 — Options, layout, duplicate keys, sort and strict integer -/

theorem witness_ofBits_all :
    Zjson.Python.Dumps.Options.ofBits 1125 =
      { indent2 := true, nonStrKeys := true, sortKeys := true,
        strictInteger := true, appendNewline := true } := rfl

theorem witness_ofBits_none :
    Zjson.Python.Dumps.Options.ofBits 0 = {} := rfl

theorem witness_ofBits_ignored :
    Zjson.Python.Dumps.Options.ofBits 1133 =
      { indent2 := true, nonStrKeys := true, sortKeys := true,
        strictInteger := true, appendNewline := true } := rfl

theorem witness_ofBits_ext :
    Zjson.Python.Dumps.Options.ofBits 1125 =
      Zjson.Python.Dumps.Options.ofBits 1133 := rfl

theorem witness_newlineIndent_zero : newlineIndent 0 = newline := rfl

theorem witness_newlineIndent_two :
    newlineIndent 2 = literal [0x0A, 0x20, 0x20] := rfl

theorem witness_normalize_last :
    objectNormalizeLast
      [([0x61], .bool true), ([0x62], .bool false), ([0x61], .null)] =
      [([0x61], .null), ([0x62], .bool false)] := by
  decide

theorem witness_normalize_first :
    objectNormalizeFirst
      [([0x61], .bool true), ([0x62], .bool false), ([0x61], .null)] =
      [([0x61], .bool true), ([0x62], .bool false)] := by
  simp [objectNormalizeFirst]

theorem witness_normalize_idempotent :
    objectNormalizeLast (objectNormalizeLast
      [([0x61], .bool true), ([0x61], .null)]) =
      objectNormalizeLast [([0x61], .bool true), ([0x61], .null)] := rfl

theorem witness_normalize_encodable :
    Zjson.JsonCodec.Encodable
      (.object (objectNormalizeLast [([0x61], .null), ([0x61], .bool true)])) :=
  objectNormalizeLast_encodable (by
    simp [Zjson.JsonCodec.Encodable, Zjson.JsonCodec.membersEncodable]
    decide)

theorem witness_loads_options_shipped :
    LoadsOptions.shipped.normalize
      [([0x61], .bool true), ([0x61], .null)] =
      objectNormalizeLast [([0x61], .bool true), ([0x61], .null)] :=
  LoadsOptions.shipped_normalize _

theorem witness_loads_policy_first :
    ({ duplicate := .keepFirst } : LoadsOptions).normalize
      [([0x61], .bool true), ([0x61], .null)] =
      objectNormalizeFirst [([0x61], .bool true), ([0x61], .null)] := rfl

theorem witness_keyLt : KeyLt [0x61] [0x62] :=
  KeyLt.head (by decide)

theorem witness_sort_sorted :
    membersSorted (sortMembers [([0x62], .null), ([0x61], .bool true)]) :=
  sortMembers_sorted _

theorem witness_sort_perm :
    (sortMembers [([0x62], .null), ([0x61], .bool true)]).Perm
      [([0x62], .null), ([0x61], .bool true)] :=
  sortMembers_perm _

theorem witness_strict_admit :
    PyLong.StrictOk { sign := .positive, digits := [1] } := by
  unfold PyLong.StrictOk
  decide

theorem witness_strict_refuse :
    ¬ PyLong.StrictOk { sign := .positive, digits := [0, 8388608] } := by
  unfold PyLong.StrictOk
  decide

theorem witness_strict_boundary :
    maxStrictInteger = 9007199254740991 := rfl

/-! ### W2 — Temporal, UUID, key, enum, dataclass and default witnesses -/

def sampleFloatText : FloatText :=
  { render := fun _ => literal [0x30]
    rfc := fun _ _ => RfcNumber.pos (NumBody.plain IntPart.zero) }

def sampleFloatKeyText : FloatKeyText :=
  { render := fun _ => literal [0x30]
    rfc := fun _ _ => RfcNumber.pos (NumBody.plain IntPart.zero) }

theorem witness_offset_rounding :
    offsetMinutes 29000000 = 0 ∧ offsetMinutes 30000000 = 1 ∧
      offsetMinutes 90000000 = 2 ∧ offsetMinutes (-90000000) = 2 := by
  decide

theorem witness_uuid_size :
    (uuidText 0x123456789abcdef0123456789abcdef0).size = 36 :=
  uuidText_size _ (by decide)

theorem witness_uuid_chars :
    (uuidText 0x123456789abcdef0123456789abcdef0).toList.all
      (fun b => decide (b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39) ∨
        (0x61 ≤ b ∧ b ≤ 0x66))) = true := by
  rw [List.all_eq_true]
  intro b hb
  exact decide_eq_true (uuidText_chars _ (by decide) b hb)

theorem witness_time_tz_refused :
    (AdapterObj.time 3 4 5 0 (some 0)).scalarText =
      some (.error .timeTzinfoSet) := rfl

theorem witness_keyText_adapter :
    (KeyValue.adapter (.uuid 0)).text sampleFloatKeyText =
      .ok (uuidText 0) := rfl

theorem witness_keyText_bool :
    (KeyValue.scalar (.bool true)).text sampleFloatKeyText =
      .ok (literal [0x74, 0x72, 0x75, 0x65]) := rfl

theorem witness_keyText_none :
    (KeyValue.scalar .none).text sampleFloatKeyText =
      .ok (literal [0x6E, 0x75, 0x6C, 0x6C]) := rfl

theorem witness_keyEligible_refused :
    (KeyValue.scalar (.int { sign := .positive, digits := [42] })).eligibleB
      ({ indent2 := false, nonStrKeys := false, sortKeys := false,
         strictInteger := false, appendNewline := false } : DumpsOptions) = false := rfl

theorem witness_keyEligible_admitted :
    (KeyValue.scalar (.int { sign := .positive, digits := [42] })).eligibleB
      { indent2 := true, nonStrKeys := true, sortKeys := true,
        strictInteger := true, appendNewline := true } = true := rfl

def enumGraph : AdapterGraph :=
  { py := { singletons := { none := 0, true := 1, false := 2 },
            heap := [(1, { obj := .bool true, refcnt := 1, immortal := true })],
            root := 0 },
    adapters := [(0, .enum 1)] }

theorem witness_enum_value :
    ADenote sampleFloatText enumGraph (fun _ => none) 0 0 (.bool true) :=
  ADenote.enum rfl
    (ADenote.bool rfl (Heap.denotes_lookup
      (e := { obj := .bool true, refcnt := 1, immortal := true }) rfl rfl))

theorem witness_dataclass_order :
    (AdapterObj.dataclass [([0x61], 1), ([0x62], 2)]).children = [1, 2] := rfl

theorem witness_default_255 :
    runDefaultChain 255 0 = .ok 255 := by
  simp [runDefaultChain_eq, defaultDepthLimit]

theorem witness_default_256 :
    runDefaultChain 256 0 = .error .defaultRecursionLimit := by
  simp [runDefaultChain_eq, defaultDepthLimit]

theorem witness_default_sibling :
    runDefaultChain 1 0 = .ok 1 := by
  simp [runDefaultChain_eq, defaultDepthLimit]

/-! ### W3 — Snapshot, cycles, exclusions, dispatch and the census -/

def snapshotGraph : AdapterGraph :=
  { py := { singletons := { none := 0, true := 1, false := 2 },
            heap := [ (0, { obj := .none, refcnt := 1, immortal := true }),
                      (1, { obj := .bool false, refcnt := 1, immortal := false }) ],
            root := 0 },
    adapters := [] }

/-- The sibling at id 1 is mutated; the snapshotted root at id 0 is not. -/
def mutatedSiblingGraph : AdapterGraph :=
  { snapshotGraph with
      py := { snapshotGraph.py with
              heap := [ (0, { obj := .none, refcnt := 1, immortal := true }),
                        (1, { obj := .bool true, refcnt := 1, immortal := false }) ] } }

/-- The snapshot graph for the ancestor control: the list at id 0 has child 1,
so the changed id 0 really is an ancestor of the snapshotted cell id 1. -/
def ancestorGraph : AdapterGraph :=
  { py := { singletons := { none := 0, true := 1, false := 2 },
            heap := [ (0, { obj := .list [1], refcnt := 1, immortal := false }),
                      (1, { obj := .none, refcnt := 1, immortal := true }) ],
            root := 0 },
    adapters := [] }

/-- The ancestor id 0 changed; the snapshot cell id 1 did not. -/
def mutatedAncestorGraph : AdapterGraph :=
  { ancestorGraph with
      py := { ancestorGraph.py with
              heap := [ (0, { obj := .list [2], refcnt := 1, immortal := false }),
                        (1, { obj := .none, refcnt := 1, immortal := true }),
                        (2, { obj := .bool true, refcnt := 1, immortal := true }) ] } }

theorem witness_ancestor_agreement :
    ancestorGraph.AgreeOn mutatedAncestorGraph.py.heap [1] := by
  intro o ho
  obtain ⟨i, hi, hreach⟩ := ho
  simp only [List.mem_singleton] at hi
  subst hi
  cases hreach with
  | refl => rfl
  | head he _ =>
      exfalso
      simp [ancestorGraph, AdapterGraph.edgeList, AdapterGraph.children,
        AdapterGraph.adapter?, Heap.lookup, PyObject.children] at he

theorem witness_ancestor_free :
    ADenote sampleFloatText mutatedAncestorGraph (fun _ => none) 0 1 .null :=
  ADenote.snapshot_stable
    (g := ancestorGraph) (h' := mutatedAncestorGraph.py.heap) (ids := [1])
    witness_ancestor_agreement
    (by intro o o' h; cases h)
    (by simp)
    (ADenote.null rfl (Heap.denotes_lookup
      (e := { obj := .none, refcnt := 1, immortal := true }) rfl rfl))

theorem witness_sibling_agreement :
    snapshotGraph.AgreeOn mutatedSiblingGraph.py.heap [0] := by
  intro o ho
  obtain ⟨i, hi, hreach⟩ := ho
  simp only [List.mem_singleton] at hi
  subst hi
  cases hreach with
  | refl => rfl
  | head he _ =>
      exfalso
      simp [snapshotGraph, AdapterGraph.edgeList, AdapterGraph.children,
        AdapterGraph.adapter?, Heap.lookup, PyObject.children] at he

theorem witness_snapshot_stable :
    ADenote sampleFloatText mutatedSiblingGraph (fun _ => none) 0 0 .null :=
  ADenote.snapshot_stable
    (g := snapshotGraph) (h' := mutatedSiblingGraph.py.heap) (ids := [0])
    witness_sibling_agreement
    (by intro o o' h; cases h)
    (by simp)
    (ADenote.null rfl (Heap.denotes_lookup
      (e := { obj := .none, refcnt := 1, immortal := true }) rfl rfl))

def listGraph : AdapterGraph :=
  { py := { singletons := { none := 0, true := 1, false := 2 },
            heap := [ (0, { obj := .list [1], refcnt := 1, immortal := false }),
                      (1, { obj := .none, refcnt := 1, immortal := true }) ],
            root := 0 },
    adapters := [] }

theorem witness_list_denote :
    ADenote sampleFloatText listGraph (fun _ => none) 0 0 (.array [.null]) :=
  ADenote.list rfl
    (Heap.denotes_lookup (e := { obj := .list [1], refcnt := 1, immortal := false })
      rfl rfl)
    (ADenoteList.cons
      (ADenote.null rfl (Heap.denotes_lookup
        (e := { obj := .none, refcnt := 1, immortal := true }) rfl rfl))
      (ADenoteList.nil 0))

def dictGraph : AdapterGraph :=
  { py := { singletons := { none := 0, true := 1, false := 2 },
            heap := [ (0, { obj := .dict [(1, 2)], refcnt := 1, immortal := false }),
                      (1, { obj := .str { kind := .ascii, codePoints := [0x61] },
                             refcnt := 1, immortal := false }),
                      (2, { obj := .bool true, refcnt := 1, immortal := true }) ],
            root := 0 },
    adapters := [] }

theorem witness_dict_denote :
    ADenote sampleFloatText dictGraph (fun _ => none) 0 0
      (.object [([0x61], .bool true)]) :=
  ADenote.dict rfl
    (Heap.denotes_lookup (e := { obj := .dict [(1, 2)], refcnt := 1, immortal := false })
      rfl rfl)
    (ADenoteMembers.cons
      (ADenote.str rfl (Heap.denotes_lookup
        (e := { obj := .str { kind := .ascii, codePoints := [0x61] },
                refcnt := 1, immortal := false }) rfl rfl))
      (ADenote.bool rfl (Heap.denotes_lookup
        (e := { obj := .bool true, refcnt := 1, immortal := true }) rfl rfl))
      (ADenoteMembers.nil 0))

def dataclassGraph : AdapterGraph :=
  { py := { singletons := { none := 0, true := 1, false := 2 },
            heap := [ (0, { obj := .other "dataclass", refcnt := 1, immortal := false }),
                      (1, { obj := .bool true, refcnt := 1, immortal := true }) ],
            root := 0 },
    adapters := [(0, .dataclass [([0x61], 1)])] }

theorem witness_dataclass_denote :
    ADenote sampleFloatText dataclassGraph (fun _ => none) 0 0
      (.object [([0x61], .bool true)]) :=
  ADenote.dataclass rfl
    (ADenoteFields.cons
      (ADenote.bool rfl (Heap.denotes_lookup
        (e := { obj := .bool true, refcnt := 1, immortal := true }) rfl rfl))
      (ADenoteFields.nil 0))

theorem witness_mutated_sibling :
    ADenote sampleFloatText mutatedSiblingGraph (fun _ => none) 0 1 (.bool true) :=
  ADenote.bool rfl (Heap.denotes_lookup
    (e := { obj := .bool true, refcnt := 1, immortal := false }) rfl rfl)

theorem witness_nan_rejected :
    PyObject.jsonPayloadB (.float Float.nan) = false := by
  decide

theorem witness_inf_rejected :
    PyObject.jsonPayloadB (.float Float.inf) = false := by
  decide

theorem witness_finite_payload :
    PyObject.jsonPayloadB (.float (Float.ofModel (Float.Model.ofBits 0))) = true := by
  decide

def enumCycleGraph : AdapterGraph :=
  { py := { singletons := { none := 0, true := 1, false := 2 },
            heap := [],
            root := 0 },
    adapters := [(0, .enum 0)] }

theorem witness_enumCycle_edge : (0, 0) ∈ enumCycleGraph.edgeList := by
  decide

theorem witness_enumCycle_unranked : ¬ enumCycleGraph.Ranked :=
  fun hr => AdapterGraph.Ranked.no_cycle (g := enumCycleGraph) hr
    witness_enumCycle_edge (AdapterGraph.Reaches.refl 0)

theorem witness_enumCycle_cyclic : enumCycleGraph.Cyclic :=
  ⟨0, 0, witness_enumCycle_edge, AdapterGraph.Reaches.refl 0⟩

theorem witness_enumGraph_ranked : enumGraph.Ranked :=
  ⟨fun o => if o = 0 then 1 else 0, by decide⟩

theorem witness_sampleGraphRanked : enumGraph.Ranked :=
  witness_enumGraph_ranked

theorem witness_ranked_no_cyclic (g : AdapterGraph) (hr : g.Ranked) :
    ¬ g.Cyclic :=
  AdapterGraph.Ranked.not_cyclic g hr

def numpyGraph : AdapterGraph :=
  { py := { singletons := { none := 0, true := 1, false := 2 },
            heap := [],
            root := 0 },
    adapters := [(0, .numpy)] }

theorem witness_numpy_refused :
    ¬ ∃ v : Value, ADenote sampleFloatText numpyGraph (fun _ => none) 0 0 v :=
  ADenote.numpy_refused rfl

def unsupportedGraph : AdapterGraph :=
  { py := { singletons := { none := 0, true := 1, false := 2 },
            heap := [],
            root := 0 },
    adapters := [(0, .unsupported "Thing")] }

theorem witness_unsupported_refused :
    ¬ ∃ v : Value, ADenote sampleFloatText unsupportedGraph (fun _ => none) 0 0 v :=
  ADenote.unsupported_refused rfl rfl

theorem witness_dispatch_native : dispatch snapshotGraph
    { options := { indent2 := false, nonStrKeys := false, sortKeys := false,
                   strictInteger := false, appendNewline := false },
      defaultPresent := false } 0 = .native := by
  decide

theorem witness_dispatch_adapter : dispatch enumGraph
    { options := { indent2 := false, nonStrKeys := false, sortKeys := false,
                   strictInteger := false, appendNewline := false },
      defaultPresent := false } 0 = .adapter := by
  decide

theorem witness_dispatch_default : dispatch unsupportedGraph
    { options := { indent2 := false, nonStrKeys := false, sortKeys := false,
                   strictInteger := false, appendNewline := false },
      defaultPresent := true } 0 = .callDefault := by
  decide

theorem witness_dispatch_refuse : dispatch numpyGraph
    { options := { indent2 := false, nonStrKeys := false, sortKeys := false,
                   strictInteger := false, appendNewline := false },
      defaultPresent := false } 0 =
      .refuse (.unsupportedType "numpy.ndarray") := by
  decide

theorem witness_default_raised :
    defaultOutcome "Thing" CallResult.raised =
      .error (.unsupportedType "Thing") := rfl

/-! ### Axiom census -/

#print axioms witness_ofBits_all
#print axioms witness_ofBits_none
#print axioms witness_ofBits_ignored
#print axioms witness_ofBits_ext
#print axioms witness_newlineIndent_zero
#print axioms witness_newlineIndent_two
#print axioms witness_normalize_last
#print axioms witness_normalize_first
#print axioms witness_normalize_idempotent
#print axioms witness_normalize_encodable
#print axioms witness_loads_options_shipped
#print axioms witness_loads_policy_first
#print axioms witness_keyLt
#print axioms witness_sort_sorted
#print axioms witness_sort_perm
#print axioms witness_strict_admit
#print axioms witness_strict_refuse
#print axioms witness_strict_boundary
#print axioms sampleFloatText
#print axioms sampleFloatKeyText
#print axioms witness_offset_rounding
#print axioms witness_uuid_size
#print axioms witness_uuid_chars
#print axioms witness_time_tz_refused
#print axioms witness_keyText_adapter
#print axioms witness_keyText_bool
#print axioms witness_keyText_none
#print axioms witness_keyEligible_refused
#print axioms witness_keyEligible_admitted
#print axioms enumGraph
#print axioms witness_enum_value
#print axioms witness_dataclass_order
#print axioms witness_default_255
#print axioms witness_default_256
#print axioms witness_default_sibling
#print axioms snapshotGraph
#print axioms mutatedSiblingGraph
#print axioms witness_snapshot_stable
#print axioms ancestorGraph
#print axioms mutatedAncestorGraph
#print axioms witness_ancestor_agreement
#print axioms witness_ancestor_free
#print axioms witness_sibling_agreement
#print axioms listGraph
#print axioms witness_list_denote
#print axioms dictGraph
#print axioms witness_dict_denote
#print axioms dataclassGraph
#print axioms witness_dataclass_denote
#print axioms witness_mutated_sibling
#print axioms witness_nan_rejected
#print axioms witness_inf_rejected
#print axioms witness_finite_payload
#print axioms enumCycleGraph
#print axioms witness_enumCycle_edge
#print axioms witness_enumCycle_unranked
#print axioms witness_enumCycle_cyclic
#print axioms witness_enumGraph_ranked
#print axioms witness_sampleGraphRanked
#print axioms witness_ranked_no_cyclic
#print axioms numpyGraph
#print axioms witness_numpy_refused
#print axioms unsupportedGraph
#print axioms witness_unsupported_refused
#print axioms witness_dispatch_native
#print axioms witness_dispatch_adapter
#print axioms witness_dispatch_default
#print axioms witness_dispatch_refuse
#print axioms witness_default_raised

end Zjson.CPython
