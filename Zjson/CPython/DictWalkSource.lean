/-
Source-level denotation for the shipped `DictWalker` in
`python/src/zigolean_json_ext.zig` (`DictWalker.init` and `DictWalker.next`).

The slice is pinned by exact text and SHA-256 digest.  The model covers the
split-instance path (`ma_values` present with the split gate, including the
per-order key-index byte and the count-overflow slow fallback), the
combined-table gate (no split values, combined keys, non-split kind, at least
8 index bytes, non-negative entry count), the `dict_keys_slow` default, and the
`PyDict_Next` interpreter-iterator fallback where a nonzero return with a
missing key or value is `error.PyFailure`.  The entry start offset is proved
from the pinned `PyDictLayout` assumptions; the interpreter's own `PyDict_Next`
iteration state and the raw entry memory remain the external X4 boundary.
`Encoder.Checks` verifies the source pin anchor and digest shape.
-/
import Zjson.CPython.Layout
import Zjson.Theory.ZigSubset.Encoder.Relation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

open Zjson.Theory.ZigSubset.Encoder

/-! ## Pinned source slice -/

/-- Exact text of `DictWalker`
(`python/src/zigolean_json_ext.zig:3764-3860`),
sha256 `f38c52fe828dceb3de6ec836d06d08f30b374cb52b82b0524b7dee591bd734e4`. -/
def dictWalkerSourceText : String :=
  "const DictWalker = struct {\n" ++
  "    obj: *PyObject,\n" ++
  "    head: *const PyDictPrefix,\n" ++
  "    /// `dict_keys_unicode` or `dict_keys_general` for a combined table,\n" ++
  "    /// `dict_keys_split` for a split instance table, or `dict_keys_slow` for\n" ++
  "    /// the interpreter iterator.\n" ++
  "    fast_kind: u8 = dict_keys_slow,\n" ++
  "    entries: [*]u8 = undefined,\n" ++
  "    values: ?[*]?*PyObject = null,\n" ++
  "    total_entries: usize = 0,\n" ++
  "    count: usize = 0,\n" ++
  "    index: usize = 0,\n" ++
  "    pos: isize = 0,\n" ++
  "\n" ++
  "    fn init(obj: *PyObject) DictWalker {\n" ++
  "        const head: *const PyDictPrefix = @ptrCast(obj);\n" ++
  "        var walker = DictWalker{ .obj = obj, .head = head };\n" ++
  "        if (head.ma_values) |values| {\n" ++
  "            if (head.ma_keys) |keys| {\n" ++
  "                if (keys.dk_kind == dict_keys_split and keys.dk_log2_index_bytes >= 3 and\n" ++
  "                    keys.dk_nentries >= 0)\n" ++
  "                {\n" ++
  "                    const indices: [*]u8 = @ptrCast(&keys.dk_indices);\n" ++
  "                    walker.entries = indices +\n" ++
  "                        (@as(usize, 1) << @as(u6, @intCast(keys.dk_log2_index_bytes)));\n" ++
  "                    walker.values = values;\n" ++
  "                    const values_addr = @intFromPtr(values);\n" ++
  "                    walker.count = @as(*const u8, @ptrFromInt(values_addr - 2)).*;\n" ++
  "                    walker.total_entries = @intCast(keys.dk_nentries);\n" ++
  "                    if (walker.count <= walker.total_entries) {\n" ++
  "                        walker.fast_kind = dict_keys_split;\n" ++
  "                    } else {\n" ++
  "                        walker.count = 0;\n" ++
  "                    }\n" ++
  "                }\n" ++
  "            }\n" ++
  "        } else if (head.ma_keys) |keys| {\n" ++
  "            if (keys.dk_kind != dict_keys_split and keys.dk_log2_index_bytes >= 3 and\n" ++
  "                keys.dk_nentries >= 0)\n" ++
  "            {\n" ++
  "                const indices: [*]u8 = @ptrCast(&keys.dk_indices);\n" ++
  "                walker.entries = indices +\n" ++
  "                    (@as(usize, 1) << @as(u6, @intCast(keys.dk_log2_index_bytes)));\n" ++
  "                walker.count = @intCast(keys.dk_nentries);\n" ++
  "                walker.fast_kind = keys.dk_kind;\n" ++
  "            }\n" ++
  "        }\n" ++
  "        return walker;\n" ++
  "    }\n" ++
  "\n" ++
  "    fn next(self: *DictWalker) EncodeFailure!?DictPair {\n" ++
  "        if (self.fast_kind == dict_keys_split) {\n" ++
  "            const entries: [*]PyDictUnicodeEntry = @ptrCast(@alignCast(self.entries));\n" ++
  "            const values = self.values.?;\n" ++
  "            const values_addr = @intFromPtr(values);\n" ++
  "            while (self.index < self.count) {\n" ++
  "                const order = self.index;\n" ++
  "                self.index += 1;\n" ++
  "                const key_index: usize = @as(*const u8, @ptrFromInt(values_addr - 3 - order)).*;\n" ++
  "                if (key_index >= self.total_entries) continue;\n" ++
  "                const key = entries[key_index].me_key orelse continue;\n" ++
  "                const value = values[key_index] orelse continue;\n" ++
  "                return .{ .key = key, .value = value };\n" ++
  "            }\n" ++
  "            return null;\n" ++
  "        }\n" ++
  "        if (self.fast_kind == dict_keys_unicode) {\n" ++
  "            const entries: [*]PyDictUnicodeEntry = @ptrCast(@alignCast(self.entries));\n" ++
  "            while (self.index < self.count) {\n" ++
  "                const index = self.index;\n" ++
  "                self.index += 1;\n" ++
  "                const value = entries[index].me_value orelse continue;\n" ++
  "                const key = entries[index].me_key orelse continue;\n" ++
  "                return .{ .key = key, .value = value };\n" ++
  "            }\n" ++
  "            return null;\n" ++
  "        }\n" ++
  "        if (self.fast_kind == dict_keys_general) {\n" ++
  "            const entries: [*]PyDictKeyEntry = @ptrCast(@alignCast(self.entries));\n" ++
  "            while (self.index < self.count) {\n" ++
  "                const index = self.index;\n" ++
  "                self.index += 1;\n" ++
  "                const value = entries[index].me_value orelse continue;\n" ++
  "                const key = entries[index].me_key orelse continue;\n" ++
  "                return .{ .key = key, .value = value };\n" ++
  "            }\n" ++
  "            return null;\n" ++
  "        }\n" ++
  "        var key_obj: ?*PyObject = null;\n" ++
  "        var value_obj: ?*PyObject = null;\n" ++
  "        if (PyDict_Next(self.obj, &self.pos, &key_obj, &value_obj) == 0) return null;\n" ++
  "        return .{\n" ++
  "            .key = key_obj orelse return error.PyFailure,\n" ++
  "            .value = value_obj orelse return error.PyFailure,\n" ++
  "        };\n" ++
  "    }\n" ++
  "};\n"

def dictWalkerSha256 : String :=
  "f38c52fe828dceb3de6ec836d06d08f30b374cb52b82b0524b7dee591bd734e4"

theorem dictWalkerSource_pin_shape : dictWalkerSha256.length = 64 := by decide

/-! ## Gate observations and init state -/

/-- The source kind constants: combined unicode/general, split, and the
`dict_keys_slow` default. -/
def dictKeysGeneral : Nat := 0
def dictKeysUnicode : Nat := 1
def dictKeysSplit : Nat := 2
def dictKeysSlow : Nat := 3

/-- The `dict` observations the source gate reads; `splitCountByte` is the
byte read at `values_addr - 2` in the split branch. -/
structure DictGateObs where
  valuesPresent : Bool
  keysPresent : Bool
  kind : Nat
  log2IndexBytes : Nat
  nentries : Int
  splitCountByte : Nat := 0
deriving Repr, DecidableEq

/-- The combined-table gate: no split values, keys present, non-split kind, at
least 8 index bytes (`log2 >= 3`), and a non-negative entry count. -/
def dictGateAccepts (L : PyDictLayout) (o : DictGateObs) : Bool :=
  (!o.valuesPresent) && o.keysPresent && (o.kind != L.splitKind) &&
    decide (3 ≤ o.log2IndexBytes) && decide (0 ≤ o.nentries)

/-- The split-instance gate: split values present, keys present, split kind,
at least 8 index bytes, and a non-negative entry count. -/
def dictSplitGateAccepts (L : PyDictLayout) (o : DictGateObs) : Bool :=
  o.valuesPresent && o.keysPresent && (o.kind == L.splitKind) &&
    decide (3 ≤ o.log2IndexBytes) && decide (0 ≤ o.nentries)

/-- The walker's fields at the source init site. -/
structure DictWalkerState where
  fastKind : Nat := dictKeysSlow
  entriesOffset : Nat := 0
  valuesPresent : Bool := false
  totalEntries : Nat := 0
  count : Nat := 0
  index : Nat := 0
  pos : Int := 0
deriving Repr, DecidableEq

/-- The all-default slow walker state. -/
def dictWalkerSlowDefault : DictWalkerState :=
  { fastKind := dictKeysSlow, entriesOffset := 0, valuesPresent := false,
    totalEntries := 0, count := 0, index := 0, pos := 0 }

/-- Source `DictWalker.init`: the split branch fills the entries pointer,
values flag, count byte, total entries and split fast kind (falling back to
the slow default with count reset when the count byte exceeds the total); the
combined branch fills the entries pointer, count and kind; otherwise the
default slow state selects the interpreter iterator. -/
def dictWalkerInitSource (L : PyDictLayout) (o : DictGateObs) : DictWalkerState :=
  if dictSplitGateAccepts L o then
    let n := o.nentries.toNat
    let base : DictWalkerState :=
      { fastKind := dictKeysSlow
        entriesOffset := L.keysIndicesOffset + (1 <<< o.log2IndexBytes)
        valuesPresent := true
        totalEntries := n
        count := o.splitCountByte
        index := 0
        pos := 0 }
    if o.splitCountByte ≤ n then
      { base with fastKind := L.splitKind }
    else
      { base with count := 0 }
  else if dictGateAccepts L o then
    { fastKind := o.kind
      entriesOffset := L.keysIndicesOffset + (1 <<< o.log2IndexBytes)
      valuesPresent := false
      totalEntries := 0
      count := o.nentries.toNat
      index := 0
      pos := 0 }
  else
    dictWalkerSlowDefault

theorem dictWalkerInit_source_accepted (L : PyDictLayout) (o : DictGateObs)
    (h : dictGateAccepts L o = true) :
    (dictWalkerInitSource L o).fastKind = o.kind ∧
      (dictWalkerInitSource L o).count = o.nentries.toNat ∧
      (dictWalkerInitSource L o).entriesOffset =
        L.keysIndicesOffset + (1 <<< o.log2IndexBytes) ∧
      (dictWalkerInitSource L o).valuesPresent = false ∧
      (dictWalkerInitSource L o).totalEntries = 0 := by
  have hvals : o.valuesPresent = false := by
    cases hv : o.valuesPresent with
    | false => rfl
    | true => simp [dictGateAccepts, hv] at h
  have hsplit : dictSplitGateAccepts L o = false := by
    simp [dictSplitGateAccepts, hvals]
  unfold dictWalkerInitSource
  simp [hsplit, h]

theorem dictWalkerInit_source_rejected (L : PyDictLayout) (o : DictGateObs)
    (hsplit : dictSplitGateAccepts L o = false)
    (h : dictGateAccepts L o = false) :
    (dictWalkerInitSource L o).fastKind = dictKeysSlow ∧
      (dictWalkerInitSource L o).count = 0 ∧
      (dictWalkerInitSource L o).entriesOffset = 0 ∧
      (dictWalkerInitSource L o).valuesPresent = false ∧
      (dictWalkerInitSource L o).totalEntries = 0 := by
  unfold dictWalkerInitSource dictWalkerSlowDefault
  simp [hsplit, h]

theorem dictWalkerInit_split_accepted (L : PyDictLayout) (o : DictGateObs)
    (h : dictSplitGateAccepts L o = true)
    (hc : o.splitCountByte ≤ o.nentries.toNat) :
    (dictWalkerInitSource L o).fastKind = L.splitKind ∧
      (dictWalkerInitSource L o).count = o.splitCountByte ∧
      (dictWalkerInitSource L o).entriesOffset =
        L.keysIndicesOffset + (1 <<< o.log2IndexBytes) ∧
      (dictWalkerInitSource L o).valuesPresent = true ∧
      (dictWalkerInitSource L o).totalEntries = o.nentries.toNat := by
  unfold dictWalkerInitSource
  simp [h, hc]

theorem dictWalkerInit_split_count_exceeds (L : PyDictLayout) (o : DictGateObs)
    (h : dictSplitGateAccepts L o = true)
    (hgt : o.nentries.toNat < o.splitCountByte) :
    (dictWalkerInitSource L o).fastKind = dictKeysSlow ∧
      (dictWalkerInitSource L o).count = 0 ∧
      (dictWalkerInitSource L o).entriesOffset =
        L.keysIndicesOffset + (1 <<< o.log2IndexBytes) ∧
      (dictWalkerInitSource L o).valuesPresent = true ∧
      (dictWalkerInitSource L o).totalEntries = o.nentries.toNat := by
  have hnot : ¬ o.splitCountByte ≤ o.nentries.toNat := by omega
  unfold dictWalkerInitSource
  simp [h, hnot]

/-- Under the pinned dict layout the accepted entries start is the
`dk_indices` offset (32) plus the index-table width `2^log2_index_bytes`. -/
theorem dictWalkerInit_entriesOffset_layout (L : PyDictLayout) (o : DictGateObs)
    (hL : L.Assumptions) (h : dictGateAccepts L o = true) :
    (dictWalkerInitSource L o).entriesOffset = 32 + (1 <<< o.log2IndexBytes) := by
  rcases hL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hIdx, _, _, _⟩
  have hvals : o.valuesPresent = false := by
    cases hv : o.valuesPresent with
    | false => rfl
    | true => simp [dictGateAccepts, hv] at h
  have hsplit : dictSplitGateAccepts L o = false := by
    simp [dictSplitGateAccepts, hvals]
  unfold dictWalkerInitSource
  simp [hsplit, h, hIdx]

/-- The pinned entry strides the combined-table readers use. -/
theorem dictWalker_entry_sizes (L : PyDictLayout) (hL : L.Assumptions) :
    L.unicodeEntrySize = 16 ∧ L.generalEntrySize = 24 := by
  rcases hL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hGen, hUni, _⟩
  exact ⟨hUni, hGen⟩

/-! ## Combined-table traversal -/

/-- One entry's observed key and value slots; either may be absent. -/
structure DictEntryObs where
  key : Option Nat
  value : Option Nat
deriving Repr, DecidableEq

/-- The combined-table scan in source order: inspect value first and skip on
null, then inspect key and skip on null, otherwise return the pair.  The
second result component is the advanced index. -/
def dictFastNextList : List DictEntryObs → Nat → Option (Nat × Nat) × Nat
  | [], idx => (none, idx)
  | e :: rest, idx =>
      match e.value with
      | none =>
          let r := dictFastNextList rest (idx + 1)
          (r.1, r.2)
      | some v =>
          match e.key with
          | none =>
              let r := dictFastNextList rest (idx + 1)
              (r.1, r.2)
          | some k => (some (k, v), idx + 1)

theorem dictFastNextList_none (xs : List DictEntryObs) (idx : Nat)
    (h : (dictFastNextList xs idx).1 = none) :
    (dictFastNextList xs idx).2 = idx + xs.length ∧
      ∀ e ∈ xs, e.value = none ∨ e.key = none := by
  induction xs generalizing idx with
  | nil =>
      simp [dictFastNextList]
  | cons e rest ih =>
      cases hv : e.value with
      | none =>
          have hrest : (dictFastNextList rest (idx + 1)).1 = none := by
            simpa [dictFastNextList, hv] using h
          have hrec := ih (idx + 1) hrest
          constructor
          · simp only [dictFastNextList, hv, List.length_cons]
            rw [hrec.1]
            omega
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Or.inl hv
            · exact hrec.2 x hx
      | some v =>
          cases hk : e.key with
          | none =>
              have hrest : (dictFastNextList rest (idx + 1)).1 = none := by
                simpa [dictFastNextList, hv, hk] using h
              have hrec := ih (idx + 1) hrest
              constructor
              · simp only [dictFastNextList, hv, hk, List.length_cons]
                rw [hrec.1]
                omega
              · intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact Or.inr hk
                · exact hrec.2 x hx
          | some k =>
              simp [dictFastNextList, hv, hk] at h

theorem dictFastNextList_some (xs : List DictEntryObs) (idx : Nat)
    (p : Nat × Nat) (h : (dictFastNextList xs idx).1 = some p) :
    ∃ pre e post, xs = pre ++ e :: post ∧
      (∀ x ∈ pre, x.value = none ∨ x.key = none) ∧
      e.key = some p.1 ∧ e.value = some p.2 ∧
      (dictFastNextList xs idx).2 = idx + pre.length + 1 := by
  induction xs generalizing idx p with
  | nil =>
      simp [dictFastNextList] at h
  | cons e rest ih =>
      cases hv : e.value with
      | none =>
          have hrest : (dictFastNextList rest (idx + 1)).1 = some p := by
            simpa [dictFastNextList, hv] using h
          rcases ih (idx + 1) p hrest with ⟨pre, e', post, hsplit, hpre, hek, hev, hpos⟩
          refine ⟨e :: pre, e', post, ?_, ?_, hek, hev, ?_⟩
          · simp [hsplit]
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Or.inl hv
            · exact hpre x hx
          · simp only [dictFastNextList, hv, List.length_cons]
            rw [hpos]
            omega
      | some v =>
          cases hk : e.key with
          | none =>
              have hrest : (dictFastNextList rest (idx + 1)).1 = some p := by
                simpa [dictFastNextList, hv, hk] using h
              rcases ih (idx + 1) p hrest with ⟨pre, e', post, hsplit, hpre, hek, hev, hpos⟩
              refine ⟨e :: pre, e', post, ?_, ?_, hek, hev, ?_⟩
              · simp [hsplit]
              · intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact Or.inr hk
                · exact hpre x hx
              · simp only [dictFastNextList, hv, hk, List.length_cons]
                rw [hpos]
                omega
          | some k =>
              have hp : p = (k, v) := by
                have h' : (k, v) = p := by
                  simpa [dictFastNextList, hv, hk] using h
                exact h'.symm
              subst p
              refine ⟨[], e, rest, ?_, ?_, ?_, ?_, ?_⟩
              · simp
              · intro x hx
                simp at hx
              · simpa using hk
              · simpa using hv
              · simp [dictFastNextList, hv, hk]

/-- The fallback `PyDict_Next` call outcome. -/
inductive DictNextOutcome where
  | exhausted
  | pair (key : Option Nat) (value : Option Nat) (nextPos : Int)
deriving Repr, DecidableEq

/-- The bounded source scan slice: at most `count - index` entries from the
current index, matching the source `while (self.index < self.count)` loop (and
empty when the index has reached or passed the count). -/
def dictWalkerFastSlice (entries : List DictEntryObs) (st : DictWalkerState) :
    List DictEntryObs :=
  (entries.drop st.index).take (st.count - st.index)

/-! ## Split-instance traversal -/

/-- The split-table observations: the per-order key-index byte, and the shared
entries' key and the per-instance values by key index. -/
structure DictSplitObs where
  keyIndexByte : Nat → Nat
  entryKey : Nat → Option Nat
  entryValue : Nat → Option Nat

/-- A split-branch skip condition at order index `idx`: out-of-range key index
or a missing key/value at the selected key index. -/
def DictSplitObs.skipsAt (o : DictSplitObs) (st : DictWalkerState) (idx : Nat) : Prop :=
  o.keyIndexByte idx ≥ st.totalEntries ∨
    o.entryKey (o.keyIndexByte idx) = none ∨
    o.entryValue (o.keyIndexByte idx) = none

/-- The split-branch loop over the bounded slice, reading the key-index byte
at each order and skipping out-of-range or missing entries in source order. -/
def dictSplitAux (o : DictSplitObs) (st : DictWalkerState) :
    Nat → Nat → Option (Nat × Nat) × Nat
  | 0, idx => (none, idx)
  | fuel + 1, idx =>
      if idx < st.count then
        let next := dictSplitAux o st fuel (idx + 1)
        if o.keyIndexByte idx ≥ st.totalEntries then next
        else
          match o.entryKey (o.keyIndexByte idx) with
          | none => next
          | some k =>
              match o.entryValue (o.keyIndexByte idx) with
              | none => next
              | some v => (some (k, v), idx + 1)
      else (none, idx)

def dictSplitNextList (o : DictSplitObs) (st : DictWalkerState) :
    Option (Nat × Nat) × Nat :=
  dictSplitAux o st (st.count - st.index) st.index

private theorem dictSplitAux_none (o : DictSplitObs) (st : DictWalkerState) :
    ∀ fuel idx, idx + fuel = st.count →
      (dictSplitAux o st fuel idx).1 = none →
      (dictSplitAux o st fuel idx).2 = st.count ∧
        ∀ j, idx ≤ j → j < st.count → o.skipsAt st j := by
  intro fuel
  induction fuel with
  | zero =>
      intro idx hsum hnone
      have hidx : idx = st.count := by omega
      subst hidx
      constructor
      · rfl
      · intro j hj1 hj2
        omega
  | succ f ih =>
      intro idx hsum hnone
      have hidxlt : idx < st.count := by omega
      by_cases hki : o.keyIndexByte idx ≥ st.totalEntries
      · simp only [dictSplitAux, if_pos hidxlt, if_pos hki] at hnone ⊢
        have hrec := ih (idx + 1) (by omega) hnone
        refine ⟨hrec.1, ?_⟩
        intro j hj1 hj2
        by_cases hje : j = idx
        · subst hje
          exact Or.inl hki
        · exact hrec.2 j (by omega) hj2
      · cases hk : o.entryKey (o.keyIndexByte idx) with
        | none =>
            simp only [dictSplitAux, if_pos hidxlt, if_neg hki, hk] at hnone ⊢
            have hrec := ih (idx + 1) (by omega) hnone
            refine ⟨hrec.1, ?_⟩
            intro j hj1 hj2
            by_cases hje : j = idx
            · subst hje
              exact Or.inr (Or.inl hk)
            · exact hrec.2 j (by omega) hj2
        | some k =>
            cases hv : o.entryValue (o.keyIndexByte idx) with
            | none =>
                simp only [dictSplitAux, if_pos hidxlt, if_neg hki, hk, hv] at hnone ⊢
                have hrec := ih (idx + 1) (by omega) hnone
                refine ⟨hrec.1, ?_⟩
                intro j hj1 hj2
                by_cases hje : j = idx
                · subst hje
                  exact Or.inr (Or.inr hv)
                · exact hrec.2 j (by omega) hj2
            | some v =>
                simp only [dictSplitAux, if_pos hidxlt, if_neg hki, hk, hv] at hnone
                simp at hnone

private theorem dictSplitAux_some (o : DictSplitObs) (st : DictWalkerState) :
    ∀ fuel idx p, idx + fuel = st.count →
      (dictSplitAux o st fuel idx).1 = some p →
      ∃ j, idx ≤ j ∧ j < st.count ∧
        (∀ t, idx ≤ t → t < j → o.skipsAt st t) ∧
        ¬ o.skipsAt st j ∧
        o.entryKey (o.keyIndexByte j) = some p.1 ∧
        o.entryValue (o.keyIndexByte j) = some p.2 ∧
        (dictSplitAux o st fuel idx).2 = j + 1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro idx p hsum hsome
      have hidx : idx = st.count := by omega
      subst hidx
      simp [dictSplitAux] at hsome
  | succ f ih =>
      intro idx p hsum hsome
      have hidxlt : idx < st.count := by omega
      by_cases hki : o.keyIndexByte idx ≥ st.totalEntries
      · simp only [dictSplitAux, if_pos hidxlt, if_pos hki] at hsome ⊢
        rcases ih (idx + 1) p (by omega) hsome with
          ⟨j, hj1, hj2, hprev, hskip, hk, hv, hpos⟩
        refine ⟨j, by omega, hj2, ?_, hskip, hk, hv, hpos⟩
        intro t ht1 ht2
        by_cases hte : t = idx
        · subst hte
          exact Or.inl hki
        · exact hprev t (by omega) ht2
      · cases hk : o.entryKey (o.keyIndexByte idx) with
        | none =>
            simp only [dictSplitAux, if_pos hidxlt, if_neg hki, hk] at hsome ⊢
            rcases ih (idx + 1) p (by omega) hsome with
              ⟨j, hj1, hj2, hprev, hskip, hk', hv', hpos⟩
            refine ⟨j, by omega, hj2, ?_, hskip, hk', hv', hpos⟩
            intro t ht1 ht2
            by_cases hte : t = idx
            · subst hte
              exact Or.inr (Or.inl hk)
            · exact hprev t (by omega) ht2
        | some k =>
            cases hv : o.entryValue (o.keyIndexByte idx) with
            | none =>
                simp only [dictSplitAux, if_pos hidxlt, if_neg hki, hk, hv] at hsome ⊢
                rcases ih (idx + 1) p (by omega) hsome with
                  ⟨j, hj1, hj2, hprev, hskip, hk', hv', hpos⟩
                refine ⟨j, by omega, hj2, ?_, hskip, hk', hv', hpos⟩
                intro t ht1 ht2
                by_cases hte : t = idx
                · subst hte
                  exact Or.inr (Or.inr hv)
                · exact hprev t (by omega) ht2
            | some v =>
                have hp : p = (k, v) := by
                  have h' : (k, v) = p := by
                    simpa [dictSplitAux, if_pos hidxlt, if_neg hki, hk, hv] using hsome
                  exact h'.symm
                subst hp
                refine ⟨idx, by omega, hidxlt, ?_, ?_, ?_, ?_, ?_⟩
                · intro t ht1 ht2
                  omega
                · intro hskip
                  rcases hskip with h1 | h1 | h1
                  · exact hki h1
                  · rw [hk] at h1; simp at h1
                  · rw [hv] at h1; simp at h1
                · exact hk
                · exact hv
                · simp [dictSplitAux, if_pos hidxlt, if_neg hki, hk, hv]

theorem dictSplitNextList_none (o : DictSplitObs) (st : DictWalkerState)
    (h : (dictSplitNextList o st).1 = none) :
    (st.index ≤ st.count → (dictSplitNextList o st).2 = st.count) ∧
      (st.count ≤ st.index → (dictSplitNextList o st).2 = st.index) ∧
      ∀ j, st.index ≤ j → j < st.count → o.skipsAt st j := by
  unfold dictSplitNextList at h ⊢
  by_cases hle : st.index ≤ st.count
  · have hsum : st.index + (st.count - st.index) = st.count := by omega
    have hrec := dictSplitAux_none o st (st.count - st.index) st.index hsum h
    constructor
    · intro _; exact hrec.1
    constructor
    · intro hle2
      have heq : st.index = st.count := by omega
      rw [hrec.1, heq]
    · exact hrec.2
  · have hfuel : st.count - st.index = 0 := by omega
    simp only [hfuel, dictSplitAux, Nat.add_zero] at h ⊢
    constructor
    · intro h1
      omega
    constructor
    · intro _; simp
    · intro j hj1 hj2
      omega

theorem dictSplitNextList_some (o : DictSplitObs) (st : DictWalkerState)
    (p : Nat × Nat) (h : (dictSplitNextList o st).1 = some p) :
    ∃ j, st.index ≤ j ∧ j < st.count ∧
      (∀ t, st.index ≤ t → t < j → o.skipsAt st t) ∧
      ¬ o.skipsAt st j ∧
      o.entryKey (o.keyIndexByte j) = some p.1 ∧
      o.entryValue (o.keyIndexByte j) = some p.2 ∧
      (dictSplitNextList o st).2 = j + 1 := by
  unfold dictSplitNextList at h ⊢
  by_cases hle : st.index ≤ st.count
  · have hsum : st.index + (st.count - st.index) = st.count := by omega
    exact dictSplitAux_some o st (st.count - st.index) st.index p hsum h
  · have hfuel : st.count - st.index = 0 := by omega
    simp [hfuel, dictSplitAux] at h

/-- Source `DictWalker.next`: split tables walk the split index/values
observations from the current index, combined unicode/general tables walk the
bounded entry slice in insertion order skipping null slots, and other kinds
call `PyDict_Next`, returning `null` at exhaustion and `error.PyFailure` if a
nonzero return lacks a key or value. -/
def dictWalkerNextSource (st : DictWalkerState) (splitObs : DictSplitObs)
    (entries : List DictEntryObs) (fallback : DictNextOutcome) :
    Except SourceError (Option (Nat × Nat) × DictWalkerState) :=
  if st.fastKind = dictKeysSplit then
    let r := dictSplitNextList splitObs st
    .ok (r.1, { st with index := r.2 })
  else if st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral then
    let r := dictFastNextList (dictWalkerFastSlice entries st) st.index
    .ok (r.1, { st with index := r.2 })
  else
    match fallback with
    | .exhausted => .ok (none, st)
    | .pair k v nextPos =>
        match k, v with
        | some k, some v => .ok (some (k, v), { st with pos := nextPos })
        | _, _ => .error .pyFailure

theorem list_take_length_le : ∀ (n : Nat) (l : List DictEntryObs),
    (l.take n).length ≤ n
  | 0, _ => by simp
  | n + 1, [] => by simp
  | n + 1, _ :: xs => by
      simpa using Nat.succ_le_succ (list_take_length_le n xs)

theorem dictWalkerNext_fast_none_spec (st : DictWalkerState)
    (splitObs : DictSplitObs) (entries : List DictEntryObs)
    (fallback : DictNextOutcome)
    (hkind : st.fastKind = 1 ∨ st.fastKind = 0)
    (hnone : (dictFastNextList (dictWalkerFastSlice entries st) st.index).1 = none) :
    dictWalkerNextSource st splitObs entries fallback =
      .ok (none, { st with index :=
        st.index + (dictWalkerFastSlice entries st).length }) ∧
      ∀ e ∈ dictWalkerFastSlice entries st, e.value = none ∨ e.key = none := by
  have hspec := dictFastNextList_none (dictWalkerFastSlice entries st) st.index hnone
  have hns : st.fastKind ≠ dictKeysSplit := by
    rcases hkind with h | h <;> rw [h] <;> decide
  have hkc : st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral := by
    rcases hkind with h | h
    · exact Or.inl h
    · exact Or.inr h
  constructor
  · unfold dictWalkerNextSource
    rw [if_neg hns, if_pos hkc]
    simp [hnone, hspec.1]
  · exact hspec.2

theorem dictWalkerNext_fast_some_spec (st : DictWalkerState)
    (splitObs : DictSplitObs) (entries : List DictEntryObs)
    (fallback : DictNextOutcome) (p : Nat × Nat)
    (hkind : st.fastKind = 1 ∨ st.fastKind = 0)
    (hsome : (dictFastNextList (dictWalkerFastSlice entries st) st.index).1 = some p) :
    ∃ pre e post, dictWalkerFastSlice entries st = pre ++ e :: post ∧
      (∀ x ∈ pre, x.value = none ∨ x.key = none) ∧
      e.key = some p.1 ∧ e.value = some p.2 ∧
      dictWalkerNextSource st splitObs entries fallback =
        .ok (some p, { st with index := st.index + pre.length + 1 }) := by
  rcases dictFastNextList_some (dictWalkerFastSlice entries st) st.index p hsome with
    ⟨pre, e, post, hsplit, hpre, hek, hev, hpos⟩
  have hns : st.fastKind ≠ dictKeysSplit := by
    rcases hkind with h | h <;> rw [h] <;> decide
  have hkc : st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral := by
    rcases hkind with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨pre, e, post, hsplit, hpre, hek, hev, ?_⟩
  unfold dictWalkerNextSource
  rw [if_neg hns, if_pos hkc]
  simp [hsome, hpos]

/-- The bounded-slice traversal cannot advance past the walker's count: when
the current index is within the count, any returned pair leaves the final index
at or before `count`. -/
theorem dictWalkerNext_fast_some_bound (st : DictWalkerState)
    (splitObs : DictSplitObs) (entries : List DictEntryObs)
    (fallback : DictNextOutcome) (p : Nat × Nat)
    (hkind : st.fastKind = 1 ∨ st.fastKind = 0)
    (hidx : st.index ≤ st.count)
    (hsome : (dictFastNextList (dictWalkerFastSlice entries st) st.index).1 = some p) :
    ∃ newIndex, newIndex ≤ st.count ∧
      dictWalkerNextSource st splitObs entries fallback =
        .ok (some p, { st with index := newIndex }) := by
  rcases dictWalkerNext_fast_some_spec st splitObs entries fallback p hkind hsome with
    ⟨pre, e, post, hsplit, hpre, hek, hev, hnext⟩
  refine ⟨st.index + pre.length + 1, ?_, hnext⟩
  have hlen : pre.length + 1 ≤ (dictWalkerFastSlice entries st).length := by
    rw [hsplit]
    simp only [List.length_append, List.length_cons]
    omega
  have htake : (dictWalkerFastSlice entries st).length ≤ st.count - st.index := by
    unfold dictWalkerFastSlice
    exact list_take_length_le _ _
  omega

theorem dictWalkerNext_split_none_spec (st : DictWalkerState)
    (splitObs : DictSplitObs) (entries : List DictEntryObs)
    (fallback : DictNextOutcome)
    (hsplit : st.fastKind = dictKeysSplit)
    (hvals : st.valuesPresent = true)
    (hidx : st.index ≤ st.count)
    (hnone : (dictSplitNextList splitObs st).1 = none) :
    dictWalkerNextSource st splitObs entries fallback =
      .ok (none, { st with index := st.count }) ∧
      ∀ j, st.index ≤ j → j < st.count → splitObs.skipsAt st j := by
  have hspec := dictSplitNextList_none splitObs st hnone
  have hres : (dictSplitNextList splitObs st).2 = st.count := hspec.1 hidx
  constructor
  · unfold dictWalkerNextSource
    rw [if_pos hsplit]
    simp [hnone, hres]
  · exact hspec.2.2

theorem dictWalkerNext_split_some_spec (st : DictWalkerState)
    (splitObs : DictSplitObs) (entries : List DictEntryObs)
    (fallback : DictNextOutcome) (p : Nat × Nat)
    (hsplit : st.fastKind = dictKeysSplit)
    (hvals : st.valuesPresent = true)
    (hsome : (dictSplitNextList splitObs st).1 = some p) :
    ∃ j, st.index ≤ j ∧ j < st.count ∧
      (∀ t, st.index ≤ t → t < j → splitObs.skipsAt st t) ∧
      ¬ splitObs.skipsAt st j ∧
      splitObs.entryKey (splitObs.keyIndexByte j) = some p.1 ∧
      splitObs.entryValue (splitObs.keyIndexByte j) = some p.2 ∧
      dictWalkerNextSource st splitObs entries fallback =
        .ok (some p, { st with index := j + 1 }) := by
  rcases dictSplitNextList_some splitObs st p hsome with
    ⟨j, hj1, hj2, hprev, hskip, hk, hv, hpos⟩
  refine ⟨j, hj1, hj2, hprev, hskip, hk, hv, ?_⟩
  unfold dictWalkerNextSource
  simp [hsplit, hsome, hpos]

theorem dictWalkerNext_split_bound (st : DictWalkerState)
    (splitObs : DictSplitObs) (entries : List DictEntryObs)
    (fallback : DictNextOutcome) (p : Nat × Nat)
    (hsplit : st.fastKind = dictKeysSplit)
    (hvals : st.valuesPresent = true)
    (hidx : st.index ≤ st.count)
    (hsome : (dictSplitNextList splitObs st).1 = some p) :
    ∃ newIndex, newIndex ≤ st.count ∧
      dictWalkerNextSource st splitObs entries fallback =
        .ok (some p, { st with index := newIndex }) := by
  rcases dictWalkerNext_split_some_spec st splitObs entries fallback p
    hsplit hvals hsome with
    ⟨j, hj1, hj2, hprev, hskip, hk, hv, hnext⟩
  exact ⟨j + 1, by omega, hnext⟩

theorem dictWalkerNext_fallback_exhausted (st : DictWalkerState)
    (splitObs : DictSplitObs) (entries : List DictEntryObs)
    (hkind : ¬ (st.fastKind = dictKeysSplit ∨
      st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral)) :
    dictWalkerNextSource st splitObs entries .exhausted = .ok (none, st) := by
  have hns : st.fastKind ≠ dictKeysSplit := by
    intro h; exact hkind (Or.inl h)
  have hnc : ¬ (st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral) := by
    intro h
    apply hkind
    rcases h with h | h
    exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr h)
  unfold dictWalkerNextSource
  rw [if_neg hns, if_neg hnc]

theorem dictWalkerNext_fallback_pair (st : DictWalkerState)
    (splitObs : DictSplitObs) (entries : List DictEntryObs)
    (k v : Nat) (nextPos : Int)
    (hkind : ¬ (st.fastKind = dictKeysSplit ∨
      st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral)) :
    dictWalkerNextSource st splitObs entries (.pair (some k) (some v) nextPos) =
      .ok (some (k, v), { st with pos := nextPos }) := by
  have hns : st.fastKind ≠ dictKeysSplit := by
    intro h; exact hkind (Or.inl h)
  have hnc : ¬ (st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral) := by
    intro h
    apply hkind
    rcases h with h | h
    exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr h)
  unfold dictWalkerNextSource
  rw [if_neg hns, if_neg hnc]

theorem dictWalkerNext_fallback_missing_key (st : DictWalkerState)
    (splitObs : DictSplitObs) (entries : List DictEntryObs)
    (v : Nat) (nextPos : Int)
    (hkind : ¬ (st.fastKind = dictKeysSplit ∨
      st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral)) :
    dictWalkerNextSource st splitObs entries (.pair none (some v) nextPos) =
      .error .pyFailure := by
  have hns : st.fastKind ≠ dictKeysSplit := by
    intro h; exact hkind (Or.inl h)
  have hnc : ¬ (st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral) := by
    intro h
    apply hkind
    rcases h with h | h
    exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr h)
  unfold dictWalkerNextSource
  rw [if_neg hns, if_neg hnc]

theorem dictWalkerNext_fallback_missing_value (st : DictWalkerState)
    (splitObs : DictSplitObs) (entries : List DictEntryObs)
    (k : Nat) (nextPos : Int)
    (hkind : ¬ (st.fastKind = dictKeysSplit ∨
      st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral)) :
    dictWalkerNextSource st splitObs entries (.pair (some k) none nextPos) =
      .error .pyFailure := by
  have hns : st.fastKind ≠ dictKeysSplit := by
    intro h; exact hkind (Or.inl h)
  have hnc : ¬ (st.fastKind = dictKeysUnicode ∨ st.fastKind = dictKeysGeneral) := by
    intro h
    apply hkind
    rcases h with h | h
    exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr h)
  unfold dictWalkerNextSource
  rw [if_neg hns, if_neg hnc]

/-! ## Concrete witnesses -/

def witnessSplitObs : DictSplitObs :=
  { keyIndexByte := fun i => match i with
      | 0 => 5
      | 1 => 0
      | 2 => 1
      | _ => 2
    entryKey := fun i => match i with
      | 0 => none
      | 1 => some 7
      | 2 => some 42
      | _ => some 0
    entryValue := fun i => match i with
      | 0 => some 1
      | 1 => none
      | 2 => some 99
      | _ => some 0 }

theorem witness_dictWalker_split :
    let L : PyDictLayout := {}
    let oSplit : DictGateObs :=
      { valuesPresent := true, keysPresent := true, kind := 2,
        log2IndexBytes := 3, nentries := 3, splitCountByte := 2 }
    let oOver : DictGateObs :=
      { valuesPresent := true, keysPresent := true, kind := 2,
        log2IndexBytes := 3, nentries := 3, splitCountByte := 4 }
    let st : DictWalkerState :=
      { fastKind := dictKeysSplit, entriesOffset := 40, valuesPresent := true,
        totalEntries := 3, count := 5, index := 0, pos := 0 }
    (dictWalkerInitSource L oSplit).fastKind = dictKeysSplit ∧
      (dictWalkerInitSource L oSplit).count = 2 ∧
      (dictWalkerInitSource L oSplit).totalEntries = 3 ∧
      (dictWalkerInitSource L oSplit).entriesOffset = 40 ∧
      (dictWalkerInitSource L oOver).fastKind = dictKeysSlow ∧
      (dictWalkerInitSource L oOver).count = 0 ∧
      (dictWalkerInitSource L oOver).totalEntries = 3 ∧
      (dictWalkerInitSource L oOver).entriesOffset = 40 ∧
      dictWalkerNextSource st witnessSplitObs [] .exhausted =
        .ok (some (42, 99), { st with index := 4 }) ∧
      (dictSplitNextList witnessSplitObs st).1 = some (42, 99) ∧
      (dictSplitNextList witnessSplitObs st).2 = 4 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, by decide, by decide⟩
  simp [dictWalkerNextSource, dictSplitNextList, dictSplitAux, witnessSplitObs]

theorem witness_dictWalker_slow_fallback :
    let st : DictWalkerState :=
      { fastKind := dictKeysSlow, entriesOffset := 0, valuesPresent := false,
        totalEntries := 0, count := 0, index := 0, pos := 7 }
    dictWalkerNextSource st witnessSplitObs [] .exhausted = .ok (none, st) := by
  rfl

#print axioms dictWalkerSource_pin_shape
#print axioms dictWalkerInit_source_accepted
#print axioms dictWalkerInit_source_rejected
#print axioms dictWalkerInit_split_accepted
#print axioms dictWalkerInit_split_count_exceeds
#print axioms dictWalkerInit_entriesOffset_layout
#print axioms dictWalker_entry_sizes
#print axioms dictFastNextList_none
#print axioms dictFastNextList_some
#print axioms dictSplitNextList_none
#print axioms dictSplitNextList_some
#print axioms list_take_length_le
#print axioms dictWalkerNext_fast_none_spec
#print axioms dictWalkerNext_fast_some_spec
#print axioms dictWalkerNext_fast_some_bound
#print axioms dictWalkerNext_split_none_spec
#print axioms dictWalkerNext_split_some_spec
#print axioms dictWalkerNext_split_bound
#print axioms dictWalkerNext_fallback_exhausted
#print axioms dictWalkerNext_fallback_pair
#print axioms dictWalkerNext_fallback_missing_key
#print axioms dictWalkerNext_fallback_missing_value
#print axioms witness_dictWalker_split
#print axioms witness_dictWalker_slow_fallback

end Zjson.CPython
