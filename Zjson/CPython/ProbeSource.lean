/-
Source-level denotations for the CPython layout probes and the cached adapter
type discovery in `python/src/zigolean_json_ext.zig`: `locateUnicodeUnits`,
`detectUnicodeLayout`, `detectLongLayout`, and `fetchAdapterTypes`.

Each slice is pinned by its exact source text and SHA-256 digest.  The models
follow the source branch order and keep the CPython API results as abstract
observations: object creation success/failure, the UTF-8 pointer result, the
aligned word probes, the long-probe objects and tag/digit reads, and the
capsule/module/attribute results.  The interpreter's own allocation, call and
exception semantics remain the external X4 boundary.  `Encoder.Checks` verifies
the source pin anchors and digest shapes.
-/
import Zjson.CPython.Layout

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.CPython

/-! ## Pinned source slices -/

/-- Exact text of `fetchAdapterTypes`
(`python/src/zigolean_json_ext.zig:1534-1598`),
sha256 `fe8d77ff90189bbb0a6200682221e659e8d4551f78b3eeaa39230958c9745563`. -/
def fetchAdapterTypesSourceText : String :=
  "fn fetchAdapterTypes() void {\n" ++
  "    if (PyCapsule_Import(\"datetime.datetime_CAPI\", 0)) |capsule| {\n" ++
  "        const slots: *const [4]?*anyopaque = @ptrCast(@alignCast(capsule));\n" ++
  "        datetime_types = .{ slots[0], slots[1], slots[2] };\n" ++
  "        timedelta_type = slots[3];\n" ++
  "        for (datetime_types) |maybe| {\n" ++
  "            if (maybe) |t| Py_IncRef(@as(*PyObject, @ptrCast(@alignCast(t))));\n" ++
  "        }\n" ++
  "        if (timedelta_type) |t| Py_IncRef(@as(*PyObject, @ptrCast(@alignCast(t))));\n" ++
  "    } else {\n" ++
  "        PyErr_Clear();\n" ++
  "    }\n" ++
  "    if (PyImport_ImportModule(\"uuid\")) |module| {\n" ++
  "        defer Py_DecRef(module);\n" ++
  "        if (PyObject_GetAttrString(module, \"UUID\")) |cls| {\n" ++
  "            if (isType(cls, @ptrCast(&PyType_Type))) {\n" ++
  "                uuid_type = cls;\n" ++
  "            } else {\n" ++
  "                Py_DecRef(cls);\n" ++
  "            }\n" ++
  "        } else {\n" ++
  "            PyErr_Clear();\n" ++
  "        }\n" ++
  "    } else {\n" ++
  "        PyErr_Clear();\n" ++
  "    }\n" ++
  "    if (PyImport_ImportModule(\"enum\")) |module| {\n" ++
  "        defer Py_DecRef(module);\n" ++
  "        if (PyObject_GetAttrString(module, \"Enum\")) |cls| {\n" ++
  "            const metaclass: ?*anyopaque = cls.ob_type;\n" ++
  "            var is_class = false;\n" ++
  "            if (metaclass) |m| {\n" ++
  "                is_class = PyType_IsSubtype(\n" ++
  "                    @ptrCast(@alignCast(m)),\n" ++
  "                    @ptrCast(&PyType_Type),\n" ++
  "                ) != 0;\n" ++
  "            }\n" ++
  "            if (is_class) {\n" ++
  "                enum_enum = @ptrCast(cls);\n" ++
  "            } else {\n" ++
  "                Py_DecRef(cls);\n" ++
  "            }\n" ++
  "        } else {\n" ++
  "            PyErr_Clear();\n" ++
  "        }\n" ++
  "    } else {\n" ++
  "        PyErr_Clear();\n" ++
  "    }\n" ++
  "    if (enum_enum) |e| {\n" ++
  "        if (PyType_GetDict(e)) |type_dict| {\n" ++
  "            defer Py_DecRef(type_dict);\n" ++
  "            const found = if (name_value) |n|\n" ++
  "                PyDict_GetItemWithError(type_dict, n)\n" ++
  "            else\n" ++
  "                PyDict_GetItemString(type_dict, \"value\");\n" ++
  "            if (found) |descriptor| {\n" ++
  "                Py_IncRef(descriptor);\n" ++
  "                enum_value_descriptor = descriptor;\n" ++
  "            }\n" ++
  "            if (PyErr_Occurred() != null) PyErr_Clear();\n" ++
  "        } else {\n" ++
  "            PyErr_Clear();\n" ++
  "        }\n" ++
  "    }\n" ++
  "}\n"

def fetchAdapterTypesSha256 : String :=
  "fe8d77ff90189bbb0a6200682221e659e8d4551f78b3eeaa39230958c9745563"

/-- Exact text of `locateUnicodeUnits`
(`python/src/zigolean_json_ext.zig:2809-2834`),
sha256 `2d2d19131623381c25a08a87bf0e61a88cbbcdc3fcf875cc5915936e7403d000`. -/
def locateUnicodeUnitsSourceText : String :=
  "fn locateUnicodeUnits(text: []const u8) usize {\n" ++
  "    const probe = PyUnicode_FromStringAndSize(text.ptr, @intCast(text.len)) orelse {\n" ++
  "        PyErr_Clear();\n" ++
  "        return 0;\n" ++
  "    };\n" ++
  "    defer Py_DecRef(probe);\n" ++
  "    var len: isize = 0;\n" ++
  "    const cached = PyUnicode_AsUTF8AndSize(probe, &len) orelse {\n" ++
  "        PyErr_Clear();\n" ++
  "        return 0;\n" ++
  "    };\n" ++
  "    if (unicode_ascii_data_offset == 0) return 0;\n" ++
  "    const head: [*]const u8 = @ptrCast(probe);\n" ++
  "    var off: usize = unicode_ascii_data_offset;\n" ++
  "    const limit = unicode_ascii_data_offset + 32;\n" ++
  "    while (off + @sizeOf(usize) <= limit) : (off += @sizeOf(usize)) {\n" ++
  "        const slot = @as(*align(1) const usize, @ptrCast(head + off)).*;\n" ++
  "        if (slot == @intFromPtr(cached) and\n" ++
  "            off >= 2 * @sizeOf(usize) and\n" ++
  "            @as(*align(1) const isize, @ptrCast(head + off - @sizeOf(usize))).* == len)\n" ++
  "        {\n" ++
  "            return off + @sizeOf(usize);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    return 0;\n" ++
  "}\n"

def locateUnicodeUnitsSha256 : String :=
  "2d2d19131623381c25a08a87bf0e61a88cbbcdc3fcf875cc5915936e7403d000"

/-- Exact text of `detectUnicodeLayout`
(`python/src/zigolean_json_ext.zig:2840-2862`),
sha256 `ba4bfb5fa3662e70cea212b39f2f016c3e4a4ccd831b8b27d5e429e194e581a6`. -/
def detectUnicodeLayoutSourceText : String :=
  "fn detectUnicodeLayout() void {\n" ++
  "    const probe = PyUnicode_FromStringAndSize(\"A\", 1) orelse {\n" ++
  "        PyErr_Clear();\n" ++
  "        return;\n" ++
  "    };\n" ++
  "    defer Py_DecRef(probe);\n" ++
  "    var len: isize = 0;\n" ++
  "    const data = PyUnicode_AsUTF8AndSize(probe, &len) orelse {\n" ++
  "        PyErr_Clear();\n" ++
  "        return;\n" ++
  "    };\n" ++
  "    const raw: [*]const u8 = @ptrCast(probe);\n" ++
  "    const delta = @intFromPtr(data) - @intFromPtr(raw);\n" ++
  "    if (delta != 40 and delta != 48) return;\n" ++
  "    unicode_ascii_data_offset = delta;\n" ++
  "    // A two-byte and a four-byte character take different code-unit kinds;\n" ++
  "    // both must locate the same header slot before the cache is trusted.\n" ++
  "    const bmp = locateUnicodeUnits(\"\\xe2\\x98\\x83\");\n" ++
  "    if (bmp == 0) return;\n" ++
  "    const astral = locateUnicodeUnits(\"\\xf0\\x9f\\x98\\x80\");\n" ++
  "    if (astral != bmp) return;\n" ++
  "    unicode_units_data_offset = bmp;\n" ++
  "}\n"

def detectUnicodeLayoutSha256 : String :=
  "ba4bfb5fa3662e70cea212b39f2f016c3e4a4ccd831b8b27d5e429e194e581a6"

/-- Exact text of `detectLongLayout`
(`python/src/zigolean_json_ext.zig:2945-2962`),
sha256 `b82ab71be9193211d4a281a622d60daa08c6986cd697da2fc89f92839f93bb82`. -/
def detectLongLayoutSourceText : String :=
  "fn detectLongLayout() void {\n" ++
  "    const probes = [_]struct { value: c_longlong, tag: usize, digit: u32 }{\n" ++
  "        .{ .value = 0, .tag = 1, .digit = 0 },\n" ++
  "        .{ .value = 12345, .tag = (1 << 3), .digit = 12345 },\n" ++
  "        .{ .value = -12345, .tag = (1 << 3) | 2, .digit = 12345 },\n" ++
  "    };\n" ++
  "    for (probes) |probe| {\n" ++
  "        const obj = PyLong_FromLongLong(probe.value) orelse {\n" ++
  "            PyErr_Clear();\n" ++
  "            return;\n" ++
  "        };\n" ++
  "        defer Py_DecRef(obj);\n" ++
  "        if (!isType(obj, @ptrCast(&PyLong_Type))) return;\n" ++
  "        if (longTag(obj) != probe.tag) return;\n" ++
  "        if (probe.digit != 0 and longDigits(obj)[0] != probe.digit) return;\n" ++
  "    }\n" ++
  "    long_fast_path = true;\n" ++
  "}\n"

def detectLongLayoutSha256 : String :=
  "b82ab71be9193211d4a281a622d60daa08c6986cd697da2fc89f92839f93bb82"

theorem probeSource_pin_shape :
    fetchAdapterTypesSha256.length = 64 ∧
      locateUnicodeUnitsSha256.length = 64 ∧
      detectUnicodeLayoutSha256.length = 64 ∧
      detectLongLayoutSha256.length = 64 := by decide

/-! ## `locateUnicodeUnits` aligned slot probe -/

/-- One aligned word probe at `off`: the source reads a `usize` slot at `off`,
requires `off >= 16`, and compares the preceding signed `isize` with the cached
length. -/
def locateSlotPasses (cached : Nat) (len : Int) (word : Nat → Nat)
    (signedWord : Nat → Int) (off : Nat) : Bool :=
  word off == cached && decide (16 ≤ off) && signedWord (off - 8) == len

theorem locateSlotPasses_true_iff (cached : Nat) (len : Int)
    (word : Nat → Nat) (signedWord : Nat → Int) (off : Nat) :
    locateSlotPasses cached len word signedWord off = true ↔
      word off = cached ∧ 16 ≤ off ∧ signedWord (off - 8) = len := by
  unfold locateSlotPasses
  simp [and_assoc]

/-- Source `locateUnicodeUnits`: creation failure, UTF-8 query failure and a
zero ASCII offset all return zero; otherwise the loop checks the four aligned
slots `asciiOff, +8, +16, +24` in order and returns the first matching offset
plus eight, or zero. -/
def locateUnicodeSome (asciiOff c : Nat) (len : Int) (word : Nat → Nat)
    (signedWord : Nat → Int) : Nat :=
  if asciiOff = 0 then 0
  else if locateSlotPasses c len word signedWord asciiOff then asciiOff + 8
  else if locateSlotPasses c len word signedWord (asciiOff + 8) then asciiOff + 16
  else if locateSlotPasses c len word signedWord (asciiOff + 16) then asciiOff + 24
  else if locateSlotPasses c len word signedWord (asciiOff + 24) then asciiOff + 32
  else 0

def locateUnicodeUnitsSource (asciiOff : Nat) (created : Bool)
    (cached : Option Nat) (len : Int) (word : Nat → Nat)
    (signedWord : Nat → Int) : Nat :=
  if created then
    match cached with
    | none => 0
    | some c => locateUnicodeSome asciiOff c len word signedWord
  else 0

/-- A successful locator result is a candidate slot offset plus eight in the
source's four-step window, with the cached pointer and length matching at the
pair's header slot. -/
theorem locateUnicodeUnits_source_bounds (asciiOff : Nat) (created : Bool)
    (cached : Option Nat) (len : Int) (word : Nat → Nat)
    (signedWord : Nat → Int) :
    let r := locateUnicodeUnitsSource asciiOff created cached len word signedWord
    r = 0 ∨ ∃ j < 4, ∃ c,
      cached = some c ∧
      let o := asciiOff + 8 * j
      r = o + 8 ∧ word o = c ∧ 16 ≤ o ∧ signedWord (o - 8) = len := by
  unfold locateUnicodeUnitsSource
  by_cases hc : created = true
  · simp only [if_pos hc]
    cases cached with
    | none => simp
    | some c =>
      dsimp only
      simp only [locateUnicodeSome]
      by_cases ha : asciiOff = 0
      · simp [ha]
      · rw [if_neg ha]
        by_cases h0 : locateSlotPasses c len word signedWord asciiOff = true
        · rw [if_pos h0]
          right
          refine ⟨0, by decide, c, rfl, ?_⟩
          simp only [Nat.mul_zero, Nat.add_zero]
          exact ⟨trivial, (locateSlotPasses_true_iff c len word signedWord asciiOff).mp h0⟩
        · rw [if_neg h0]
          by_cases h1 : locateSlotPasses c len word signedWord (asciiOff + 8) = true
          · rw [if_pos h1]
            right
            refine ⟨1, by decide, c, rfl, ?_⟩
            have hp := locateSlotPasses_true_iff c len word signedWord (asciiOff + 8) |>.mp h1
            have hm : (8 : Nat) * 1 = 8 := by decide
            rw [hm]
            exact ⟨by omega, hp.1, by omega, hp.2.2⟩
          · rw [if_neg h1]
            by_cases h2 : locateSlotPasses c len word signedWord (asciiOff + 16) = true
            · rw [if_pos h2]
              right
              refine ⟨2, by decide, c, rfl, ?_⟩
              have hp := locateSlotPasses_true_iff c len word signedWord (asciiOff + 16) |>.mp h2
              have hm : (8 : Nat) * 2 = 16 := by decide
              rw [hm]
              exact ⟨by omega, hp.1, by omega, hp.2.2⟩
            · rw [if_neg h2]
              by_cases h3 : locateSlotPasses c len word signedWord (asciiOff + 24) = true
              · rw [if_pos h3]
                right
                refine ⟨3, by decide, c, rfl, ?_⟩
                have hp := locateSlotPasses_true_iff c len word signedWord (asciiOff + 24) |>.mp h3
                have hm : (8 : Nat) * 3 = 24 := by decide
                rw [hm]
                exact ⟨by omega, hp.1, by omega, hp.2.2⟩
              · rw [if_neg h3]
                simp
  · rw [if_neg hc]
    simp

/-- Failure outcomes return zero: no probe object, no cached pointer, or a
zero measured ASCII offset leaves the units offset undetected. -/
theorem locateUnicodeUnits_source_zero (asciiOff : Nat) (created : Bool)
    (cached : Option Nat) (len : Int) (word : Nat → Nat)
    (signedWord : Nat → Int)
    (h : created = false ∨ cached = none ∨ asciiOff = 0) :
    locateUnicodeUnitsSource asciiOff created cached len word signedWord = 0 := by
  unfold locateUnicodeUnitsSource
  cases created with
  | false => simp
  | true =>
      cases cached with
      | none => simp
      | some c =>
          rcases h with h | h | h
          · contradiction
          · contradiction
          · simp [locateUnicodeSome, h]

/-! ## `detectUnicodeLayout` probe control -/

/-- The two global offsets the probe writes: compact ASCII data and compact
non-ASCII cached units. -/
structure UnicodeLayoutState where
  asciiOffset : Nat := 0
  unitsOffset : Nat := 0
deriving Repr, DecidableEq

/-- Source `detectUnicodeLayout` over its failed-presence and call outcomes.  The
ASCII offset is committed before the two units probes; the units offset is
committed only when both locate a nonzero matching slot. -/
def detectUnicodeLayoutSource (s : UnicodeLayoutState) (created : Bool)
    (data : Option Nat) (probeAddr : Nat) (bmp astral : Nat) :
    UnicodeLayoutState :=
  if created then
    match data with
    | none => s
    | some d =>
        let delta := d - probeAddr
        if delta = 40 ∨ delta = 48 then
          let s1 := { s with asciiOffset := delta }
          if bmp = 0 ∨ astral ≠ bmp then s1
          else { s1 with unitsOffset := bmp }
        else s
  else s

/-- The probe writes only 40 or 48 to the ASCII offset. -/
theorem detectUnicodeLayout_ascii_values (s : UnicodeLayoutState)
    (created : Bool) (data : Option Nat) (probeAddr bmp astral : Nat) :
    (detectUnicodeLayoutSource s created data probeAddr bmp astral).asciiOffset =
        s.asciiOffset ∨
      (detectUnicodeLayoutSource s created data probeAddr bmp astral).asciiOffset = 40 ∨
      (detectUnicodeLayoutSource s created data probeAddr bmp astral).asciiOffset = 48 := by
  unfold detectUnicodeLayoutSource
  by_cases hc : created = true
  · simp only [if_pos hc]
    cases data with
    | none => simp
    | some d =>
        dsimp only
        by_cases hd : d - probeAddr = 40 ∨ d - probeAddr = 48
        · simp only [if_pos hd]
          by_cases hu : bmp = 0 ∨ astral ≠ bmp
          · simp [hu]; exact Or.inr hd
          · simp [hu]; exact Or.inr hd
        · simp only [if_neg hd]; simp
  · simp only [if_neg hc]; simp

/-- A units offset is committed only when both probes locate the same nonzero
slot; the value is that reported slot offset. -/
theorem detectUnicodeLayout_units_values (s : UnicodeLayoutState)
    (created : Bool) (data : Option Nat) (probeAddr bmp astral : Nat) :
    (detectUnicodeLayoutSource s created data probeAddr bmp astral).unitsOffset =
        s.unitsOffset ∨
      ((detectUnicodeLayoutSource s created data probeAddr bmp astral).unitsOffset = bmp ∧
        bmp ≠ 0 ∧ astral = bmp) := by
  unfold detectUnicodeLayoutSource
  by_cases hc : created = true
  · simp only [if_pos hc]
    cases data with
    | none => simp
    | some d =>
        dsimp only
        by_cases hd : d - probeAddr = 40 ∨ d - probeAddr = 48
        · simp only [if_pos hd]
          by_cases hu : bmp = 0 ∨ astral ≠ bmp
          · rw [if_pos hu]; left; rfl
          · rw [if_neg hu]
            have hb : bmp ≠ 0 := fun h => hu (Or.inl h)
            have ha : astral = bmp := by
              have := hu
              simp only [not_or] at this
              by_cases hne : astral = bmp
              · exact hne
              · exact absurd hne this.2
            right
            exact ⟨rfl, hb, ha⟩
        · rw [if_neg hd]; simp
  · rw [if_neg hc]; simp

/-- The probe's result as a `UnicodeProbe` observation. -/
def UnicodeLayoutState.probe (r : UnicodeLayoutState) : UnicodeProbe :=
  { asciiDetected := decide (r.asciiOffset ≠ 0)
    asciiOffset := r.asciiOffset
    unitsDetected := decide (r.unitsOffset ≠ 0)
    unitsOffset := r.unitsOffset }

/-- From the shipped zero starting state, a successful probe produces a
`UnicodeProbe` consistent with the measured layout whenever the located units
slot is the pinned layout offset; any failure leaves the interpreter path. -/
theorem detectUnicodeLayout_probe_consistent (L : PyUnicodeLayout)
    (s : UnicodeLayoutState) (created : Bool) (data : Option Nat)
    (probeAddr bmp astral : Nat)
    (hL : L.Assumptions)
    (hs : s.asciiOffset = 0 ∧ s.unitsOffset = 0)
    (hUnits : let r := detectUnicodeLayoutSource s created data probeAddr bmp astral
      r.unitsOffset = 0 ∨ r.unitsOffset = L.unitsDataOffset) :
    (detectUnicodeLayoutSource s created data probeAddr bmp astral).probe.Consistent L := by
  have hascii := detectUnicodeLayout_ascii_values s created data probeAddr bmp astral
  rcases hL with ⟨_, _, _, _, _, _, _, hAD, hAAD, _, _, _⟩
  unfold UnicodeProbe.Consistent UnicodeProbe.readMode
  dsimp only [UnicodeLayoutState.probe]
  constructor
  · intro h
    have hne : (detectUnicodeLayoutSource s created data probeAddr bmp astral).asciiOffset ≠ 0 :=
      of_decide_eq_true h
    rcases hascii with h0 | h0 | h0
    · exact absurd (h0.trans hs.1) hne
    · exact Or.inl (h0.trans hAD.symm)
    · exact Or.inr (h0.trans hAAD.symm)
  · constructor
    · intro h
      have hne : (detectUnicodeLayoutSource s created data probeAddr bmp astral).unitsOffset ≠ 0 :=
        of_decide_eq_true h
      rcases hUnits with h0 | h0
      · exact absurd h0 hne
      · exact h0
    · intro h
      simp [UnicodeProbe.readMode, h.1, h.2]

/-! ## `detectLongLayout` probe control -/

/-- The pinned expected tag and first digit for one probe. -/
structure LongProbeCase where
  expectedTag : Nat
  expectedDigit : Nat
deriving Repr, DecidableEq

/-- The source observations for one `PyLong_FromLongLong` probe. -/
structure LongProbeObs where
  createdOk : Bool
  exactLong : Bool
  tag : Nat
  firstDigit : Nat
deriving Repr, DecidableEq

def longProbeCase0 : LongProbeCase := { expectedTag := 1, expectedDigit := 0 }
def longProbeCase1 : LongProbeCase := { expectedTag := 8, expectedDigit := 12345 }
def longProbeCase2 : LongProbeCase := { expectedTag := 10, expectedDigit := 12345 }

/-- One probe passes when creation and exact-type checks succeed, the tag
matches, and (unless the expected digit is zero) the first digit matches. -/
def longProbePass (c : LongProbeCase) (o : LongProbeObs) : Bool :=
  o.createdOk && o.exactLong && (o.tag == c.expectedTag) &&
    (c.expectedDigit == 0 || o.firstDigit == c.expectedDigit)

/-- The state the three-probe loop writes: `long_fast_path`. -/
structure LongDetectionState where
  fastPath : Bool := false
deriving Repr, DecidableEq

/-- Source `detectLongLayout`: all three probes must pass before the fast path
is enabled; any failing probe (including creation failure) returns with the
previous flag. -/
def detectLongLayoutSource (s : LongDetectionState)
    (o0 o1 o2 : LongProbeObs) : LongDetectionState :=
  if longProbePass longProbeCase0 o0 && longProbePass longProbeCase1 o1 &&
      longProbePass longProbeCase2 o2
  then { s with fastPath := true }
  else s

theorem detectLongLayout_source_denotation (s : LongDetectionState)
    (o0 o1 o2 : LongProbeObs) :
    (detectLongLayoutSource s o0 o1 o2).fastPath =
      if longProbePass longProbeCase0 o0 && longProbePass longProbeCase1 o1 &&
          longProbePass longProbeCase2 o2
      then true else s.fastPath := by
  unfold detectLongLayoutSource
  by_cases h : (longProbePass longProbeCase0 o0 && longProbePass longProbeCase1 o1 &&
      longProbePass longProbeCase2 o2) = true
  · simp [h]
  · simp [h]

/-- Starting from the shipped false flag, the three probe observations enable
the fast path iff every creation, exact-type, tag and applicable digit check
passes. -/
theorem detectLongLayout_source_enables
    (o0 o1 o2 : LongProbeObs)
    (h : longProbePass longProbeCase0 o0 = true ∧
      longProbePass longProbeCase1 o1 = true ∧
      longProbePass longProbeCase2 o2 = true) :
    (detectLongLayoutSource { fastPath := false } o0 o1 o2).fastPath = true := by
  simp [detectLongLayoutSource, h.1, h.2.1, h.2.2]

/-- A failing first probe (including `PyLong_FromLongLong` returning null) leaves
the flag false. -/
theorem detectLongLayout_source_stops_on_failure
    (o0 o1 o2 : LongProbeObs)
    (h : longProbePass longProbeCase0 o0 = false) :
    (detectLongLayoutSource { fastPath := false } o0 o1 o2).fastPath = false := by
  simp [detectLongLayoutSource, h]

/-- The probe constants match any layout carrying the pinned `PyLongLayout`
assumptions, so a successful detection witnesses `LongProbe.Consistent`. -/
def detectedLongProbeValues : LongProbe :=
  { zeroTag := 1, positiveTag := 8, negativeTag := 10,
    zeroDigit := 0, positiveDigit := 12345, negativeDigit := 12345 }

theorem detectedLongProbeValues_consistent (L : PyLongLayout)
    (hL : L.Assumptions) :
    detectedLongProbeValues.Consistent L := by
  obtain ⟨hTag, -, -, -, -, -, hShift, hPos, hNeg, hZero, hZeroTag⟩ := hL
  simp [LongProbe.Consistent, detectedLongProbeValues, hTag, hShift, hPos, hNeg,
    hZero, hZeroTag]

/-! ## `fetchAdapterTypes` cached type discovery -/

/-- The four capsule slots imported from `datetime.datetime_CAPI`. -/
structure CapsuleSlots where
  s0 : Option Nat
  s1 : Option Nat
  s2 : Option Nat
  s3 : Option Nat
deriving Repr, DecidableEq

/-- Observations of the UUID module/attribute fetch and exact-type test. -/
structure UuidFetchObs where
  module : Option Nat
  attr : Option Nat
  exactType : Bool
deriving Repr, DecidableEq

/-- Observations of the enum module/attribute fetch, metaclass read and subtype
test.  The subtype call is consulted only when the metaclass is present. -/
structure EnumFetchObs where
  module : Option Nat
  attr : Option Nat
  classMeta : Option Nat
  subtype : Bool
deriving Repr, DecidableEq

/-- The cached adapter globals plus a trace of retain/release/clear operations,
so the source loop and defer paths are observable. -/
structure AdapterTypeState where
  datetimeTypes : List (Option Nat) := [none, none, none]
  timedeltaType : Option Nat := none
  uuidType : Option Nat := none
  enumEnum : Option Nat := none
  enumValueDescriptor : Option Nat := none
  incRefs : List Nat := []
  decRefs : List Nat := []
  errClears : Nat := 0
deriving Repr, DecidableEq

/-- Observations of the `enum` value-descriptor block: the dict lookup
result, the cached `name_value` presence, the two dict-item lookup outcomes,
and the pending-interpreter-error check. -/
structure EnumDescriptorObs where
  typeDict : Option Nat
  nameValuePresent : Bool
  foundWithName : Option Nat
  foundWithString : Option Nat
  errorOccurred : Bool
deriving Repr, DecidableEq

/-- Source enum value-descriptor fetch: absent `enum_enum` leaves state
unchanged; a missing type dict clears the error; otherwise it selects
`PyDict_GetItemWithError` or `PyDict_GetItemString` by `name_value` presence,
retains and stores a found descriptor, releases the deferred type dict, and
clears a pending error. -/
def fetchEnumDescriptor (s : AdapterTypeState) (enumEnum : Option Nat)
    (o : EnumDescriptorObs) : AdapterTypeState :=
  match enumEnum with
  | none => s
  | some _ =>
      match o.typeDict with
      | none => { s with errClears := s.errClears + 1 }
      | some td =>
          let found := if o.nameValuePresent then o.foundWithName else o.foundWithString
          let base :=
            match found with
            | none => s
            | some d =>
                { s with enumValueDescriptor := some d
                         incRefs := s.incRefs ++ [d] }
          let deferred := { base with decRefs := base.decRefs ++ [td] }
          if o.errorOccurred then
            { deferred with errClears := deferred.errClears + 1 }
          else deferred

theorem fetchEnumDescriptor_no_enum (s : AdapterTypeState)
    (o : EnumDescriptorObs) :
    fetchEnumDescriptor s none o = s := rfl

theorem fetchEnumDescriptor_dict_missing_clears (s : AdapterTypeState)
    (e : Nat) (o : EnumDescriptorObs) (htd : o.typeDict = none) :
    (fetchEnumDescriptor s (some e) o).enumValueDescriptor = s.enumValueDescriptor ∧
      (fetchEnumDescriptor s (some e) o).incRefs = s.incRefs ∧
      (fetchEnumDescriptor s (some e) o).decRefs = s.decRefs ∧
      (fetchEnumDescriptor s (some e) o).errClears = s.errClears + 1 := by
  simp [fetchEnumDescriptor, htd]

theorem fetchEnumDescriptor_found (s : AdapterTypeState)
    (e td d : Nat) (o : EnumDescriptorObs)
    (htd : o.typeDict = some td)
    (hfound : (if o.nameValuePresent then o.foundWithName else o.foundWithString) = some d) :
    fetchEnumDescriptor s (some e) o =
      let base := { s with enumValueDescriptor := some d,
                            incRefs := s.incRefs ++ [d],
                            decRefs := s.decRefs ++ [td] }
      if o.errorOccurred then
        { base with errClears := base.errClears + 1 }
      else base := by
  simp [fetchEnumDescriptor, htd, hfound]

theorem fetchEnumDescriptor_missing (s : AdapterTypeState)
    (e td : Nat) (o : EnumDescriptorObs)
    (htd : o.typeDict = some td)
    (hfound : (if o.nameValuePresent then o.foundWithName else o.foundWithString) = none) :
    (fetchEnumDescriptor s (some e) o).enumValueDescriptor = s.enumValueDescriptor ∧
      (fetchEnumDescriptor s (some e) o).incRefs = s.incRefs ∧
      (fetchEnumDescriptor s (some e) o).decRefs = s.decRefs ++ [td] ∧
      (fetchEnumDescriptor s (some e) o).errClears =
        s.errClears + (if o.errorOccurred then 1 else 0) := by
  simp [fetchEnumDescriptor, htd, hfound]
  cases o.errorOccurred <;> simp

theorem fetchEnumDescriptor_name_dispatch (s : AdapterTypeState)
    (e td : Nat) (o : EnumDescriptorObs) (htd : o.typeDict = some td) :
    (fetchEnumDescriptor s (some e) { o with nameValuePresent := true }).enumValueDescriptor =
        (match o.foundWithName with | some d => some d | none => s.enumValueDescriptor) ∧
      (fetchEnumDescriptor s (some e) { o with nameValuePresent := false }).enumValueDescriptor =
        (match o.foundWithString with | some d => some d | none => s.enumValueDescriptor) := by
  constructor
  · cases hname : o.foundWithName <;>
      by_cases herr : o.errorOccurred = true <;>
        simp [fetchEnumDescriptor, htd, hname, herr]
  · cases hstr : o.foundWithString <;>
      by_cases herr : o.errorOccurred = true <;>
        simp [fetchEnumDescriptor, htd, hstr, herr]

def fetchDatetimeTypes (s : AdapterTypeState)
    (capsule : Option CapsuleSlots) : AdapterTypeState :=
  match capsule with
  | none => { s with errClears := s.errClears + 1 }
  | some c =>
      let dts : List (Option Nat) := [c.s0, c.s1, c.s2]
      let held : List Nat := dts.filterMap id ++
        (match c.s3 with | some t => [t] | none => [])
      { s with datetimeTypes := dts, timedeltaType := c.s3,
               incRefs := s.incRefs ++ held }

def fetchUuidType (s : AdapterTypeState) (o : UuidFetchObs) : AdapterTypeState :=
  match o.module with
  | none => { s with errClears := s.errClears + 1 }
  | some m =>
      let base :=
        match o.attr with
        | none => { s with errClears := s.errClears + 1 }
        | some cls =>
            if o.exactType then { s with uuidType := some cls }
            else { s with decRefs := s.decRefs ++ [cls] }
      { base with decRefs := base.decRefs ++ [m] }

def fetchEnumType (s : AdapterTypeState) (o : EnumFetchObs) : AdapterTypeState :=
  match o.module with
  | none => { s with errClears := s.errClears + 1 }
  | some m =>
      let base :=
        match o.attr with
        | none => { s with errClears := s.errClears + 1 }
        | some cls =>
            let isClass :=
              match o.classMeta with
              | none => false
              | some _ => o.subtype
            if isClass then { s with enumEnum := some cls }
            else { s with decRefs := s.decRefs ++ [cls] }
      { base with decRefs := base.decRefs ++ [m] }

/-- Source `fetchAdapterTypes`: the datetime capsule is imported first, then the
UUID module/attribute and exact type check, then the enum module/attribute and
metaclass subtype check, then the enum value-descriptor lookup; each module's
`defer` releases it after the attribute branch, and each failed fetch clears its
error and leaves that adapter disabled. -/
def fetchAdapterTypesSource (s : AdapterTypeState)
    (capsule : Option CapsuleSlots) (uuid : UuidFetchObs)
    (enum : EnumFetchObs) (desc : EnumDescriptorObs) : AdapterTypeState :=
  let s1 := fetchDatetimeTypes s capsule
  let s2 := fetchUuidType s1 uuid
  let s3 := fetchEnumType s2 enum
  fetchEnumDescriptor s3 s3.enumEnum desc

theorem fetchAdapterTypes_source_denotation (s : AdapterTypeState)
    (capsule : Option CapsuleSlots) (uuid : UuidFetchObs)
    (enum : EnumFetchObs) (desc : EnumDescriptorObs) :
    fetchAdapterTypesSource s capsule uuid enum desc =
      let s3 := fetchEnumType (fetchUuidType (fetchDatetimeTypes s capsule) uuid) enum
      fetchEnumDescriptor s3 s3.enumEnum desc := rfl

theorem fetchEnumDescriptor_preserves_datetime (s : AdapterTypeState)
    (enumEnum : Option Nat) (o : EnumDescriptorObs) :
    (fetchEnumDescriptor s enumEnum o).datetimeTypes = s.datetimeTypes ∧
      (fetchEnumDescriptor s enumEnum o).timedeltaType = s.timedeltaType := by
  unfold fetchEnumDescriptor
  cases enumEnum with
  | none => simp
  | some e =>
      cases o.typeDict with
      | none => simp
      | some td =>
          cases (if o.nameValuePresent then o.foundWithName else o.foundWithString) with
          | none =>
              cases o.errorOccurred <;> simp
          | some d =>
              cases o.errorOccurred <;> simp

theorem fetchEnumDescriptor_preserves_uuid (s : AdapterTypeState)
    (enumEnum : Option Nat) (o : EnumDescriptorObs) :
    (fetchEnumDescriptor s enumEnum o).uuidType = s.uuidType := by
  unfold fetchEnumDescriptor
  cases enumEnum with
  | none => simp
  | some e =>
      cases o.typeDict with
      | none => simp
      | some td =>
          cases (if o.nameValuePresent then o.foundWithName else o.foundWithString) with
          | none =>
              cases o.errorOccurred <;> simp
          | some d =>
              cases o.errorOccurred <;> simp

theorem fetchEnumDescriptor_preserves_enumEnum (s : AdapterTypeState)
    (enumEnum : Option Nat) (o : EnumDescriptorObs) :
    (fetchEnumDescriptor s enumEnum o).enumEnum = s.enumEnum := by
  unfold fetchEnumDescriptor
  cases enumEnum with
  | none => simp
  | some e =>
      cases o.typeDict with
      | none => simp
      | some td =>
          cases (if o.nameValuePresent then o.foundWithName else o.foundWithString) with
          | none =>
              cases o.errorOccurred <;> simp
          | some d =>
              cases o.errorOccurred <;> simp

theorem fetchEnumDescriptor_replaces_previous (s : AdapterTypeState)
    (e td d prev : Nat) (o : EnumDescriptorObs)
    (htd : o.typeDict = some td)
    (hfound : (if o.nameValuePresent then o.foundWithName else o.foundWithString) = some d) :
    (fetchEnumDescriptor { s with enumValueDescriptor := some prev } (some e) o).enumValueDescriptor =
      some d := by
  simp [fetchEnumDescriptor, htd, hfound]
  cases o.errorOccurred <;> simp

theorem witness_fetchAdapterTypes_descriptor :
    fetchEnumDescriptor
        { datetimeTypes := [none, none, none], timedeltaType := none,
          uuidType := some 4, enumEnum := some 11, enumValueDescriptor := none,
          incRefs := [1, 2], decRefs := [3], errClears := 0 }
        (some 11)
        { typeDict := some 20, nameValuePresent := true,
          foundWithName := some 30, foundWithString := some 40,
          errorOccurred := true } =
      { datetimeTypes := [none, none, none], timedeltaType := none,
        uuidType := some 4, enumEnum := some 11, enumValueDescriptor := some 30,
        incRefs := [1, 2, 30], decRefs := [3, 20], errClears := 1 } ∧
    fetchEnumDescriptor
        { datetimeTypes := [none, none, none], timedeltaType := none,
          uuidType := some 4, enumEnum := none, enumValueDescriptor := none,
          incRefs := [], decRefs := [], errClears := 2 }
        none
        { typeDict := some 20, nameValuePresent := false,
          foundWithName := none, foundWithString := some 40,
          errorOccurred := false } =
      { datetimeTypes := [none, none, none], timedeltaType := none,
        uuidType := some 4, enumEnum := none, enumValueDescriptor := none,
        incRefs := [], decRefs := [], errClears := 2 } := by
  decide

theorem fetchUuidType_preserves_datetime (s : AdapterTypeState)
    (o : UuidFetchObs) :
    (fetchUuidType s o).datetimeTypes = s.datetimeTypes ∧
      (fetchUuidType s o).timedeltaType = s.timedeltaType := by
  unfold fetchUuidType
  cases o.module with
  | none => simp
  | some m =>
      cases o.attr with
      | none => simp
      | some cls => cases o.exactType <;> simp

theorem fetchEnumType_preserves_datetime (s : AdapterTypeState)
    (o : EnumFetchObs) :
    (fetchEnumType s o).datetimeTypes = s.datetimeTypes ∧
      (fetchEnumType s o).timedeltaType = s.timedeltaType := by
  unfold fetchEnumType
  cases o.module with
  | none => simp
  | some m =>
      cases o.attr with
      | none => simp
      | some cls =>
          cases o.classMeta with
          | none => cases o.subtype <;> simp
          | some _ => cases o.subtype <;> simp

theorem fetchAdapterTypes_datetime_success (s : AdapterTypeState)
    (c : CapsuleSlots) (uuid : UuidFetchObs) (enum : EnumFetchObs)
    (desc : EnumDescriptorObs) :
    (fetchAdapterTypesSource s (some c) uuid enum desc).datetimeTypes =
        [c.s0, c.s1, c.s2] ∧
      (fetchAdapterTypesSource s (some c) uuid enum desc).timedeltaType = c.s3 := by
  unfold fetchAdapterTypesSource
  have h1 := fetchUuidType_preserves_datetime (fetchDatetimeTypes s (some c)) uuid
  have h2 := fetchEnumType_preserves_datetime
    (fetchUuidType (fetchDatetimeTypes s (some c)) uuid) enum
  let s3 := fetchEnumType (fetchUuidType (fetchDatetimeTypes s (some c)) uuid) enum
  have h3 := fetchEnumDescriptor_preserves_datetime s3 s3.enumEnum desc
  constructor
  · simpa [s3, fetchDatetimeTypes] using h3.1.trans (h2.1.trans h1.1)
  · simpa [s3, fetchDatetimeTypes] using h3.2.trans (h2.2.trans h1.2)

theorem fetchAdapterTypes_datetime_failure (s : AdapterTypeState)
    (uuid : UuidFetchObs) (enum : EnumFetchObs) (desc : EnumDescriptorObs) :
    (fetchAdapterTypesSource s none uuid enum desc).datetimeTypes = s.datetimeTypes ∧
      (fetchAdapterTypesSource s none uuid enum desc).timedeltaType = s.timedeltaType := by
  unfold fetchAdapterTypesSource
  have h1 := fetchUuidType_preserves_datetime (fetchDatetimeTypes s none) uuid
  have h2 := fetchEnumType_preserves_datetime
    (fetchUuidType (fetchDatetimeTypes s none) uuid) enum
  let s3 := fetchEnumType (fetchUuidType (fetchDatetimeTypes s none) uuid) enum
  have h3 := fetchEnumDescriptor_preserves_datetime s3 s3.enumEnum desc
  simpa [s3, fetchDatetimeTypes] using And.intro (h3.1.trans (h2.1.trans h1.1))
    (h3.2.trans (h2.2.trans h1.2))

/-- A successful UUID attribute fetch takes the exact type and releases only the
module through the `defer`. -/
theorem fetchAdapterTypes_uuid_branch (s : AdapterTypeState)
    (m cls : Nat) :
    (fetchUuidType s { module := some m, attr := some cls, exactType := true }).uuidType =
        some cls ∧
      (fetchUuidType s { module := some m, attr := some cls, exactType := true }).decRefs =
        s.decRefs ++ [m] := by
  simp [fetchUuidType]

/-- A non-exact UUID attribute releases the rejected class before the module
defer, and leaves the cached UUID type unchanged. -/
theorem fetchAdapterTypes_uuid_rejects_non_exact (s : AdapterTypeState)
    (m cls : Nat) :
    (fetchUuidType s { module := some m, attr := some cls, exactType := false }).uuidType =
        s.uuidType ∧
      (fetchUuidType s { module := some m, attr := some cls, exactType := false }).decRefs =
        s.decRefs ++ [cls, m] := by
  simp [fetchUuidType]

/-- The enum class check requires both a present metaclass and the subtype test,
and the module release follows the class release. -/
theorem fetchAdapterTypes_enum_branch (s : AdapterTypeState) (m cls : Nat)
    (mc : Option Nat) (subtype : Bool) :
    (fetchEnumType s { module := some m, attr := some cls, classMeta := mc, subtype := subtype }).enumEnum =
        (if (mc.isSome && subtype) = true then some cls else s.enumEnum) ∧
      (fetchEnumType s { module := some m, attr := some cls, classMeta := mc, subtype := subtype }).decRefs =
        s.decRefs ++
          (if (mc.isSome && subtype) = true then [] else [cls]) ++ [m] := by
  unfold fetchEnumType
  cases mc with
  | none => cases subtype <;> simp
  | some x => cases subtype <;> simp

theorem fetchAdapterTypes_uuid_missing_module_clears (s : AdapterTypeState)
    (uuid : UuidFetchObs) :
    (fetchUuidType s { uuid with module := none }).uuidType = s.uuidType ∧
      (fetchUuidType s { uuid with module := none }).errClears =
        s.errClears + 1 := by
  simp [fetchUuidType]

theorem fetchAdapterTypes_enum_missing_module_clears (s : AdapterTypeState)
    (enum : EnumFetchObs) :
    (fetchEnumType s { enum with module := none }).enumEnum = s.enumEnum ∧
      (fetchEnumType s { enum with module := none }).errClears =
        s.errClears + 1 := by
  simp [fetchEnumType]

#print axioms probeSource_pin_shape
#print axioms locateSlotPasses_true_iff
#print axioms locateUnicodeUnits_source_bounds
#print axioms locateUnicodeUnits_source_zero
#print axioms detectUnicodeLayout_ascii_values
#print axioms detectUnicodeLayout_units_values
#print axioms detectUnicodeLayout_probe_consistent
#print axioms detectLongLayout_source_denotation
#print axioms detectLongLayout_source_enables
#print axioms detectLongLayout_source_stops_on_failure
#print axioms detectedLongProbeValues_consistent
#print axioms fetchEnumDescriptor_no_enum
#print axioms fetchEnumDescriptor_dict_missing_clears
#print axioms fetchEnumDescriptor_found
#print axioms fetchEnumDescriptor_missing
#print axioms fetchEnumDescriptor_name_dispatch
#print axioms fetchEnumDescriptor_replaces_previous
#print axioms witness_fetchAdapterTypes_descriptor
#print axioms fetchAdapterTypes_source_denotation
#print axioms fetchEnumDescriptor_preserves_datetime
#print axioms fetchEnumDescriptor_preserves_uuid
#print axioms fetchEnumDescriptor_preserves_enumEnum
#print axioms fetchUuidType_preserves_datetime
#print axioms fetchEnumType_preserves_datetime
#print axioms fetchAdapterTypes_datetime_success
#print axioms fetchAdapterTypes_datetime_failure
#print axioms fetchAdapterTypes_uuid_branch
#print axioms fetchAdapterTypes_uuid_rejects_non_exact
#print axioms fetchAdapterTypes_enum_branch
#print axioms fetchAdapterTypes_uuid_missing_module_clears
#print axioms fetchAdapterTypes_enum_missing_module_clears

end Zjson.CPython
