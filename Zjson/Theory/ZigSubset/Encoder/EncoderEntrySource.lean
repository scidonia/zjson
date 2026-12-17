/-
Source-level denotation for the pinned compact/indented entry writers, the
indented array-item loop and the pair-snapshot dictionary loop in
`python/src/zigolean_json_ext.zig`.

The slices are pinned by exact text and SHA-256 digest.  Each model records the
same branch order as the source: the `std.math.add` failure before any write,
the first-item comma test, the cursor refill checks, the key write, the
indented newline/space/has-items updates, the final `writeItemCursor` call and
the begin/entry/end dictionary sequence.  Cursor bytes, refill storage and the
CPython objects passed to `writeItemCursor` and `encodeEntryPlain` remain
abstract observations (X3/X4/X5); the source control flow is stated exactly
over those observations.  No wall row is assumed as a theorem premise.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

/-! ## Pinned source slices -/

/-- Exact text of `encodeEntryTextCompact`
(`python/src/zigolean_json_ext.zig:4349-4368`),
sha256 `a93405cb423d0061bf64fa0569e23f082a6e80de6a5524277bf5232d412aef51`. -/
def encodeEntryTextCompactSourceText : String :=
  "inline fn encodeEntryTextCompact(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    first: *bool,\n" ++
  "    body: []const u8,\n" ++
  "    value: *PyObject,\n" ++
  ") EncodeFailure!void {\n" ++
  "    const need = std.math.add(usize, json_encode.scalar_room + 5, body.len) catch\n" ++
  "        return error.NoMemory;\n" ++
  "    if (c.room() < need) try c.refill(need);\n" ++
  "    if (first.*) {\n" ++
  "        first.* = false;\n" ++
  "    } else {\n" ++
  "        c.p[0] = ',';\n" ++
  "        c.p += 1;\n" ++
  "    }\n" ++
  "    try c.putKeyReserved(body);\n" ++
  "    if (c.room() < json_encode.scalar_room) try c.refill(json_encode.scalar_room);\n" ++
  "    try writeItemCursor(.options, ctx, c, value);\n" ++
  "}\n"

def encodeEntryTextCompactSha256 : String :=
  "a93405cb423d0061bf64fa0569e23f082a6e80de6a5524277bf5232d412aef51"

/-- Exact text of `encodeEntryTextIndented`
(`python/src/zigolean_json_ext.zig:4370-4397`),
sha256 `fc5ffbfc0729891c2698e73935f2c440210a384fec670c400107bafbeb13905a`. -/
def encodeEntryTextIndentedSourceText : String :=
  "inline fn encodeEntryTextIndented(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    first: *bool,\n" ++
  "    body: []const u8,\n" ++
  "    value: *PyObject,\n" ++
  ") EncodeFailure!void {\n" ++
  "    const depth = ctx.enc.guard.depth;\n" ++
  "    const indent = depth * 2;\n" ++
  "    const need = std.math.add(usize, json_encode.scalar_room + indent + 6, body.len) catch\n" ++
  "        return error.NoMemory;\n" ++
  "    if (c.room() < need) try c.refill(need);\n" ++
  "    if (first.*) {\n" ++
  "        first.* = false;\n" ++
  "    } else {\n" ++
  "        c.p[0] = ',';\n" ++
  "        c.p += 1;\n" ++
  "    }\n" ++
  "    c.p[0] = '\\n';\n" ++
  "    if (indent != 0) json_encode.writeSpaces(c.p + 1, indent);\n" ++
  "    c.p += 1 + indent;\n" ++
  "    ctx.enc.has_items[depth - 1] = true;\n" ++
  "    try c.putKeyReserved(body);\n" ++
  "    if (c.room() < json_encode.scalar_room + 1) try c.refill(json_encode.scalar_room + 1);\n" ++
  "    c.p[0] = ' ';\n" ++
  "    c.p += 1;\n" ++
  "    try writeItemCursor(.options, ctx, c, value);\n" ++
  "}\n"

def encodeEntryTextIndentedSha256 : String :=
  "fc5ffbfc0729891c2698e73935f2c440210a384fec670c400107bafbeb13905a"

/-- Exact text of `writeIndentedList`
(`python/src/zigolean_json_ext.zig:3687-3711`),
sha256 `7b7b453f3a303cf48a8bd70763324c18839a27ed57c91c1678cdb140ae6bd972`. -/
def writeIndentedListSourceText : String :=
  "fn writeIndentedList(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    items: [*]*PyObject,\n" ++
  "    count: usize,\n" ++
  ") EncodeFailure!void {\n" ++
  "    const depth = ctx.enc.guard.depth;\n" ++
  "    const indent = depth * 2;\n" ++
  "    const need = indent + 2 + json_encode.scalar_room;\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i < count) : (i += 1) {\n" ++
  "        if (c.room() < need) try c.refill(need);\n" ++
  "        var p = c.p;\n" ++
  "        if (i != 0) {\n" ++
  "            p[0] = ',';\n" ++
  "            p += 1;\n" ++
  "        }\n" ++
  "        p[0] = '\\n';\n" ++
  "        if (indent != 0) json_encode.writeSpaces(p + 1, indent);\n" ++
  "        p += 1 + indent;\n" ++
  "        c.p = p;\n" ++
  "        ctx.enc.has_items[depth - 1] = true;\n" ++
  "        try writeItemCursor(.options, ctx, c, items[i]);\n" ++
  "    }\n" ++
  "}\n"

def writeIndentedListSha256 : String :=
  "7b7b453f3a303cf48a8bd70763324c18839a27ed57c91c1678cdb140ae6bd972"

/-- Exact text of `encodeDictPairs`
(`python/src/zigolean_json_ext.zig:3397-3412`),
sha256 `0b84afa166ed9ae04c6b2715195576610bae46e9de76fe255259c8124fb4c66c`. -/
def encodeDictPairsSourceText : String :=
  "inline fn encodeDictPairs(\n" ++
  "    comptime mode: Walk,\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    guard: *PyObject,\n" ++
  "    pairs: [*]const SnapshotPair,\n" ++
  "    count: usize,\n" ++
  ") EncodeFailure!void {\n" ++
  "    try ctx.enc.beginObjectAt(c, guard, mode == .options);\n" ++
  "    var first = true;\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i < count) : (i += 1) {\n" ++
  "        try encodeEntryPlain(mode, ctx, c, &first, pairs[i].key, pairs[i].value);\n" ++
  "    }\n" ++
  "    return ctx.enc.endObjectAt(c, mode == .options);\n" ++
  "}\n"

def encodeDictPairsSha256 : String :=
  "0b84afa166ed9ae04c6b2715195576610bae46e9de76fe255259c8124fb4c66c"

theorem encoderEntry_pin_shape :
    encodeEntryTextCompactSha256.length = 64 ∧
      encodeEntryTextIndentedSha256.length = 64 ∧
      writeIndentedListSha256.length = 64 ∧
      encodeDictPairsSha256.length = 64 := by
  decide

/-! ## Compact entry writer -/

/-- The abstract cursor/context observations for `encodeEntryTextCompact`:
the room checks, refill outcomes, the first flag, the key write and the item
write.  The `roomAfterKey` field is the cursor room observed after the key
write. -/
structure EntryTextObs where
  scalarRoom : Nat
  bodyLen : Nat
  room : Nat
  refill : Nat → Except SourceError Unit
  first : Bool
  putKey : Except SourceError Unit
  roomAfterKey : Nat
  writeItem : Except SourceError Unit

/-- Observable result of the compact entry writer: the source outcome, the
final `first` flag, and whether the separating comma was written. -/
structure EntryTextOutcome where
  result : Except SourceError Unit
  firstOut : Bool
  commaWritten : Bool
deriving Repr

/-- `usize` max on the x86-64 target. -/
def usizeMax : Nat := 2^64 - 1

/-- The source `std.math.add(usize, a, b)` overflow check, with `usize` max
`2^64 - 1`. -/
def addUsize (a b : Nat) : Option Nat :=
  if a ≤ usizeMax ∧ b ≤ usizeMax ∧ a + b ≤ usizeMax then some (a + b) else none

/-- Exact branch model of `encodeEntryTextCompact`. -/
def encodeEntryTextCompactSource (o : EntryTextObs) : EntryTextOutcome :=
  match addUsize (o.scalarRoom + 5) o.bodyLen with
  | none =>
      { result := .error .noMemory, firstOut := o.first, commaWritten := false }
  | some need =>
      match (if o.room < need then o.refill need else .ok ()) with
      | .error e =>
          { result := .error e, firstOut := o.first, commaWritten := false }
      | .ok () =>
          let firstOut := false
          let commaWritten := !o.first
          match o.putKey with
          | .error e =>
              { result := .error e, firstOut := firstOut,
                commaWritten := commaWritten }
          | .ok () =>
              match (if o.roomAfterKey < o.scalarRoom then
                  o.refill o.scalarRoom else .ok ()) with
              | .error e =>
                  { result := .error e, firstOut := firstOut,
                    commaWritten := commaWritten }
              | .ok () =>
                  { result := o.writeItem, firstOut := firstOut,
                    commaWritten := commaWritten }

theorem encodeEntryTextCompact_source_denotation (o : EntryTextObs) :
    encodeEntryTextCompactSource o =
      match addUsize (o.scalarRoom + 5) o.bodyLen with
      | none =>
          { result := .error .noMemory, firstOut := o.first, commaWritten := false }
      | some need =>
          match (if o.room < need then o.refill need else .ok ()) with
          | .error e =>
              { result := .error e, firstOut := o.first, commaWritten := false }
          | .ok () =>
              let firstOut := false
              let commaWritten := !o.first
              match o.putKey with
              | .error e =>
                  { result := .error e, firstOut := firstOut,
                    commaWritten := commaWritten }
              | .ok () =>
                  match (if o.roomAfterKey < o.scalarRoom then
                      o.refill o.scalarRoom else .ok ()) with
                  | .error e =>
                      { result := .error e, firstOut := firstOut,
                        commaWritten := commaWritten }
                  | .ok () =>
                      { result := o.writeItem, firstOut := firstOut,
                        commaWritten := commaWritten } := rfl

theorem encodeEntryTextCompact_overflow (o : EntryTextObs)
    (h : addUsize (o.scalarRoom + 5) o.bodyLen = none) :
    (encodeEntryTextCompactSource o).result = .error .noMemory ∧
      (encodeEntryTextCompactSource o).firstOut = o.first ∧
      (encodeEntryTextCompactSource o).commaWritten = false := by
  simp [encodeEntryTextCompactSource, h]

theorem encodeEntryTextCompact_refill_failure (o : EntryTextObs) (need : Nat)
    (e : SourceError)
    (hneed : addUsize (o.scalarRoom + 5) o.bodyLen = some need)
    (hroom : o.room < need) (hrefill : o.refill need = .error e) :
    (encodeEntryTextCompactSource o).result = .error e ∧
      (encodeEntryTextCompactSource o).firstOut = o.first ∧
      (encodeEntryTextCompactSource o).commaWritten = false := by
  simp [encodeEntryTextCompactSource, hneed, hroom, hrefill]

theorem encodeEntryTextCompact_first_true (o : EntryTextObs) (need : Nat)
    (hneed : addUsize (o.scalarRoom + 5) o.bodyLen = some need)
    (hrefill : (if o.room < need then o.refill need else .ok ()) = .ok ())
    (hfirst : o.first = true) (hkey : o.putKey = .ok ())
    (hrefill2 : (if o.roomAfterKey < o.scalarRoom then
      o.refill o.scalarRoom else .ok ()) = .ok ()) :
    (encodeEntryTextCompactSource o).result = o.writeItem ∧
      (encodeEntryTextCompactSource o).firstOut = false ∧
      (encodeEntryTextCompactSource o).commaWritten = false := by
  simp [encodeEntryTextCompactSource, hneed, hrefill, hfirst, hkey, hrefill2]

theorem encodeEntryTextCompact_first_false (o : EntryTextObs) (need : Nat)
    (hneed : addUsize (o.scalarRoom + 5) o.bodyLen = some need)
    (hrefill : (if o.room < need then o.refill need else .ok ()) = .ok ())
    (hfirst : o.first = false) (hkey : o.putKey = .ok ())
    (hrefill2 : (if o.roomAfterKey < o.scalarRoom then
      o.refill o.scalarRoom else .ok ()) = .ok ()) :
    (encodeEntryTextCompactSource o).result = o.writeItem ∧
      (encodeEntryTextCompactSource o).firstOut = false ∧
      (encodeEntryTextCompactSource o).commaWritten = true := by
  simp [encodeEntryTextCompactSource, hneed, hrefill, hfirst, hkey, hrefill2]

theorem encodeEntryTextCompact_key_failure (o : EntryTextObs) (need : Nat)
    (e : SourceError)
    (hneed : addUsize (o.scalarRoom + 5) o.bodyLen = some need)
    (hrefill : (if o.room < need then o.refill need else .ok ()) = .ok ())
    (hkey : o.putKey = .error e) :
    (encodeEntryTextCompactSource o).result = .error e ∧
      (encodeEntryTextCompactSource o).firstOut = false ∧
      (encodeEntryTextCompactSource o).commaWritten = !o.first := by
  simp [encodeEntryTextCompactSource, hneed, hrefill, hkey]

theorem encodeEntryTextCompact_second_refill_failure (o : EntryTextObs)
    (need : Nat) (e : SourceError)
    (hneed : addUsize (o.scalarRoom + 5) o.bodyLen = some need)
    (hrefill : (if o.room < need then o.refill need else .ok ()) = .ok ())
    (hkey : o.putKey = .ok ())
    (hroom2 : o.roomAfterKey < o.scalarRoom)
    (hrefill2 : o.refill o.scalarRoom = .error e) :
    (encodeEntryTextCompactSource o).result = .error e ∧
      (encodeEntryTextCompactSource o).firstOut = false ∧
      (encodeEntryTextCompactSource o).commaWritten = !o.first := by
  simp [encodeEntryTextCompactSource, hneed, hrefill, hkey, hroom2, hrefill2]

/-! ## Indented entry writer -/

/-- The abstract cursor/context observations for `encodeEntryTextIndented`,
including the guard depth that determines indentation and the `has_items`
index. -/
structure EntryTextIndentedObs where
  scalarRoom : Nat
  bodyLen : Nat
  depth : Nat
  room : Nat
  refill : Nat → Except SourceError Unit
  first : Bool
  putKey : Except SourceError Unit
  roomAfterKey : Nat
  writeItem : Except SourceError Unit

/-- Observable result of the indented entry writer: the outcome and the
separator/newline/spaces/has-items/space writes with their positions. -/
structure EntryTextIndentedOutcome where
  result : Except SourceError Unit
  firstOut : Bool
  commaWritten : Bool
  newlineWritten : Bool
  spacesWritten : Bool
  hasItemsSet : Bool
  hasItemsIndex : Nat
  spaceWritten : Bool
deriving Repr

private def compactIndentOutcome (result : Except SourceError Unit)
    (first : Bool) : EntryTextIndentedOutcome :=
  { result := result, firstOut := first, commaWritten := false,
    newlineWritten := false, spacesWritten := false, hasItemsSet := false,
    hasItemsIndex := 0, spaceWritten := false }

/-- Exact branch model of `encodeEntryTextIndented`.  The source assumes a
positive guard depth whenever an indented entry is written, so
`hasItemsIndex = depth - 1` records the `has_items[depth - 1]` store. -/
def encodeEntryTextIndentedSource (o : EntryTextIndentedObs) :
    EntryTextIndentedOutcome :=
  let indent := o.depth * 2
  match addUsize (o.scalarRoom + indent + 6) o.bodyLen with
  | none => compactIndentOutcome (.error .noMemory) o.first
  | some need =>
      match (if o.room < need then o.refill need else .ok ()) with
      | .error e => compactIndentOutcome (.error e) o.first
      | .ok () =>
          let firstOut := false
          let commaWritten := !o.first
          let hasItemsIndex := o.depth - 1
          match o.putKey with
          | .error e =>
              { result := .error e, firstOut := firstOut,
                commaWritten := commaWritten, newlineWritten := true,
                spacesWritten := decide (indent ≠ 0), hasItemsSet := true,
                hasItemsIndex := hasItemsIndex, spaceWritten := false }
          | .ok () =>
              match (if o.roomAfterKey < o.scalarRoom + 1 then
                  o.refill (o.scalarRoom + 1) else .ok ()) with
              | .error e =>
                  { result := .error e, firstOut := firstOut,
                    commaWritten := commaWritten, newlineWritten := true,
                    spacesWritten := decide (indent ≠ 0), hasItemsSet := true,
                    hasItemsIndex := hasItemsIndex, spaceWritten := false }
              | .ok () =>
                  { result := o.writeItem, firstOut := firstOut,
                    commaWritten := commaWritten, newlineWritten := true,
                    spacesWritten := decide (indent ≠ 0), hasItemsSet := true,
                    hasItemsIndex := hasItemsIndex, spaceWritten := true }

theorem encodeEntryTextIndented_overflow (o : EntryTextIndentedObs)
    (h : addUsize (o.scalarRoom + o.depth * 2 + 6) o.bodyLen = none) :
    (encodeEntryTextIndentedSource o).result = .error .noMemory ∧
      (encodeEntryTextIndentedSource o).newlineWritten = false ∧
      (encodeEntryTextIndentedSource o).commaWritten = false := by
  simp [encodeEntryTextIndentedSource, compactIndentOutcome, h]

theorem encodeEntryTextIndented_refill_failure (o : EntryTextIndentedObs)
    (need : Nat) (e : SourceError)
    (hneed : addUsize (o.scalarRoom + o.depth * 2 + 6) o.bodyLen = some need)
    (hroom : o.room < need) (hrefill : o.refill need = .error e) :
    (encodeEntryTextIndentedSource o).result = .error e ∧
      (encodeEntryTextIndentedSource o).newlineWritten = false ∧
      (encodeEntryTextIndentedSource o).commaWritten = false := by
  simp [encodeEntryTextIndentedSource, compactIndentOutcome, hneed, hroom,
    hrefill]

theorem encodeEntryTextIndented_first_true (o : EntryTextIndentedObs)
    (need : Nat)
    (hneed : addUsize (o.scalarRoom + o.depth * 2 + 6) o.bodyLen = some need)
    (hrefill : (if o.room < need then o.refill need else .ok ()) = .ok ())
    (hfirst : o.first = true) (hkey : o.putKey = .ok ())
    (hrefill2 : (if o.roomAfterKey < o.scalarRoom + 1 then
      o.refill (o.scalarRoom + 1) else .ok ()) = .ok ()) :
    (encodeEntryTextIndentedSource o).result = o.writeItem ∧
      (encodeEntryTextIndentedSource o).firstOut = false ∧
      (encodeEntryTextIndentedSource o).commaWritten = false ∧
      (encodeEntryTextIndentedSource o).newlineWritten = true ∧
      (encodeEntryTextIndentedSource o).spacesWritten =
        decide (o.depth * 2 ≠ 0) ∧
      (encodeEntryTextIndentedSource o).hasItemsSet = true ∧
      (encodeEntryTextIndentedSource o).hasItemsIndex = o.depth - 1 ∧
      (encodeEntryTextIndentedSource o).spaceWritten = true := by
  simp [encodeEntryTextIndentedSource, hneed, hrefill, hfirst, hkey,
    hrefill2]

theorem encodeEntryTextIndented_first_false (o : EntryTextIndentedObs)
    (need : Nat)
    (hneed : addUsize (o.scalarRoom + o.depth * 2 + 6) o.bodyLen = some need)
    (hrefill : (if o.room < need then o.refill need else .ok ()) = .ok ())
    (hfirst : o.first = false) (hkey : o.putKey = .ok ())
    (hrefill2 : (if o.roomAfterKey < o.scalarRoom + 1 then
      o.refill (o.scalarRoom + 1) else .ok ()) = .ok ()) :
    (encodeEntryTextIndentedSource o).result = o.writeItem ∧
      (encodeEntryTextIndentedSource o).firstOut = false ∧
      (encodeEntryTextIndentedSource o).commaWritten = true ∧
      (encodeEntryTextIndentedSource o).newlineWritten = true ∧
      (encodeEntryTextIndentedSource o).spaceWritten = true := by
  simp [encodeEntryTextIndentedSource, hneed, hrefill, hfirst, hkey,
    hrefill2]

theorem encodeEntryTextIndented_key_failure (o : EntryTextIndentedObs)
    (need : Nat) (e : SourceError)
    (hneed : addUsize (o.scalarRoom + o.depth * 2 + 6) o.bodyLen = some need)
    (hrefill : (if o.room < need then o.refill need else .ok ()) = .ok ())
    (hkey : o.putKey = .error e) :
    (encodeEntryTextIndentedSource o).result = .error e ∧
      (encodeEntryTextIndentedSource o).firstOut = false ∧
      (encodeEntryTextIndentedSource o).commaWritten = !o.first ∧
      (encodeEntryTextIndentedSource o).newlineWritten = true ∧
      (encodeEntryTextIndentedSource o).hasItemsSet = true ∧
      (encodeEntryTextIndentedSource o).spaceWritten = false := by
  simp [encodeEntryTextIndentedSource, hneed, hrefill, hkey]

theorem encodeEntryTextIndented_second_refill_failure
    (o : EntryTextIndentedObs) (need : Nat) (e : SourceError)
    (hneed : addUsize (o.scalarRoom + o.depth * 2 + 6) o.bodyLen = some need)
    (hrefill : (if o.room < need then o.refill need else .ok ()) = .ok ())
    (hkey : o.putKey = .ok ())
    (hroom2 : o.roomAfterKey < o.scalarRoom + 1)
    (hrefill2 : o.refill (o.scalarRoom + 1) = .error e) :
    (encodeEntryTextIndentedSource o).result = .error e ∧
      (encodeEntryTextIndentedSource o).firstOut = false ∧
      (encodeEntryTextIndentedSource o).commaWritten = !o.first ∧
      (encodeEntryTextIndentedSource o).newlineWritten = true ∧
      (encodeEntryTextIndentedSource o).hasItemsSet = true ∧
      (encodeEntryTextIndentedSource o).spaceWritten = false := by
  simp [encodeEntryTextIndentedSource, hneed, hrefill, hkey, hroom2, hrefill2]

/-! ## Indented array-item loop -/

/-- One iteration's abstract cursor observations for `writeIndentedList`. -/
structure IndentedListItemObs where
  room : Nat
  refill : Nat → Except SourceError Unit
  writeItem : Except SourceError Unit

/-- Observable result of one emitted indented array item. -/
structure IndentedListItemOutcome where
  itemResult : Except SourceError Unit
  commaWritten : Bool
  newlineWritten : Bool
  spacesWritten : Bool
  hasItemsSet : Bool
  hasItemsIndex : Nat
deriving Repr

/-- Observable result of the `writeIndentedList` loop: the error (if any) and
the outcomes of the items attempted in order. -/
structure IndentedListOutcome where
  result : Except SourceError Unit
  itemOutcomes : List IndentedListItemOutcome
deriving Repr

private def indentedListItemStart (depth : Nat) :
    IndentedListItemOutcome :=
  { itemResult := .ok (), commaWritten := false, newlineWritten := false,
    spacesWritten := false, hasItemsSet := false, hasItemsIndex := 0 }

private def indentedListNeed (scalarRoom depth : Nat) : Nat :=
  depth * 2 + 2 + scalarRoom

/-- Exact source loop of `writeIndentedList` over a list of per-iteration
cursor observations.  Iteration `i` writes a comma when `i ≠ 0`, a newline,
`depth * 2` spaces when nonzero, sets `has_items[depth - 1]`, and calls
`writeItemCursor`. -/
def writeIndentedListSource (scalarRoom depth : Nat) :
    Nat → List IndentedListItemObs → IndentedListOutcome
  | _, [] => { result := .ok (), itemOutcomes := [] }
  | i, o :: rest =>
      let need := indentedListNeed scalarRoom depth
      match (if o.room < need then o.refill need else .ok ()) with
      | .error e =>
          { result := .error e,
            itemOutcomes :=
              [ { indentedListItemStart depth with
                  itemResult := .error e, hasItemsIndex := depth - 1 } ] }
      | .ok () =>
          let separator :=
            { indentedListItemStart depth with
                commaWritten := decide (i ≠ 0),
                newlineWritten := true,
                spacesWritten := decide (depth * 2 ≠ 0),
                hasItemsSet := true, hasItemsIndex := depth - 1 } 
          match o.writeItem with
          | .error e =>
              { result := .error e,
                itemOutcomes :=
                  [ { separator with itemResult := .error e } ] }
          | .ok () =>
              let tail := writeIndentedListSource scalarRoom depth (i + 1) rest
              { result := tail.result,
                itemOutcomes :=
                  { separator with itemResult := .ok () } :: tail.itemOutcomes }

/-- Every successful item in the loop records its separator, newline,
indentation and `has_items` update; errors stop the loop. -/
theorem writeIndentedListSource_cons_ok (scalarRoom depth i : Nat)
    (o : IndentedListItemObs) (rest : List IndentedListItemObs)
    (hrefill : (if o.room < indentedListNeed scalarRoom depth then
      o.refill (indentedListNeed scalarRoom depth) else .ok ()) = .ok ())
    (hwrite : o.writeItem = .ok ()) :
    writeIndentedListSource scalarRoom depth i (o :: rest) =
      let tail := writeIndentedListSource scalarRoom depth (i + 1) rest
      { result := tail.result,
        itemOutcomes :=
          { itemResult := .ok (),
            commaWritten := decide (i ≠ 0), newlineWritten := true,
            spacesWritten := decide (depth * 2 ≠ 0), hasItemsSet := true,
            hasItemsIndex := depth - 1 } :: tail.itemOutcomes } := by
  simp [writeIndentedListSource, hrefill, hwrite]

theorem writeIndentedListSource_cons_refill_failure (scalarRoom depth i : Nat)
    (o : IndentedListItemObs) (rest : List IndentedListItemObs)
    (e : SourceError) (hroom : o.room < indentedListNeed scalarRoom depth)
    (hrefill : o.refill (indentedListNeed scalarRoom depth) = .error e) :
    writeIndentedListSource scalarRoom depth i (o :: rest) =
      { result := .error e,
        itemOutcomes :=
          [ { itemResult := .error e, commaWritten := false,
              newlineWritten := false, spacesWritten := false,
              hasItemsSet := false, hasItemsIndex := depth - 1 } ] } := by
  simp [writeIndentedListSource, hroom, hrefill, indentedListItemStart]

theorem writeIndentedListSource_cons_write_failure (scalarRoom depth i : Nat)
    (o : IndentedListItemObs) (rest : List IndentedListItemObs)
    (e : SourceError)
    (hrefill : (if o.room < indentedListNeed scalarRoom depth then
      o.refill (indentedListNeed scalarRoom depth) else .ok ()) = .ok ())
    (hwrite : o.writeItem = .error e) :
    writeIndentedListSource scalarRoom depth i (o :: rest) =
      { result := .error e,
        itemOutcomes :=
          [ { itemResult := .error e, commaWritten := decide (i ≠ 0),
              newlineWritten := true,
              spacesWritten := decide (depth * 2 ≠ 0), hasItemsSet := true,
              hasItemsIndex := depth - 1 } ] } := by
  simp [writeIndentedListSource, hrefill, hwrite, indentedListItemStart]

theorem writeIndentedListSource_nil (scalarRoom depth i : Nat) :
    writeIndentedListSource scalarRoom depth i [] =
      { result := .ok (), itemOutcomes := [] } := rfl

/-! ## Pair-snapshot dictionary loop -/

/-- Abstract observations of `encodeDictPairs`: the begin/entry/end outcomes
and the number of entries, represented by the list of per-pair entry outcomes. -/
structure DictPairsObs where
  beginObject : Except SourceError Unit
  entries : List (Except SourceError Unit)
  endObject : Except SourceError Unit
deriving Repr

/-- Observable result of `encodeDictPairs`: the outcome, whether the object was
begun, how many entries were attempted (including a failing entry), and
whether the object was ended. -/
structure DictPairsOutcome where
  result : Except SourceError Unit
  began : Bool
  entriesAttempted : Nat
  ended : Bool
deriving Repr

/-- Exact branch model of the pair-snapshot dictionary loop. -/
def encodeDictPairsLoop (endObject : Except SourceError Unit) :
    List (Except SourceError Unit) → Nat → DictPairsOutcome
  | [], done =>
      match endObject with
      | .error e =>
          { result := .error e, began := true, entriesAttempted := done,
            ended := false }
      | .ok () =>
          { result := .ok (), began := true, entriesAttempted := done,
            ended := true }
  | e :: rest, done =>
      match e with
      | .error err =>
          { result := .error err, began := true,
            entriesAttempted := done + 1, ended := false }
      | .ok () => encodeDictPairsLoop endObject rest (done + 1)

def encodeDictPairsSource (o : DictPairsObs) : DictPairsOutcome :=
  match o.beginObject with
  | .error e =>
      { result := .error e, began := false, entriesAttempted := 0,
        ended := false }
  | .ok () => encodeDictPairsLoop o.endObject o.entries 0

theorem encodeDictPairs_source_denotation (o : DictPairsObs) :
    encodeDictPairsSource o =
      match o.beginObject with
      | .error e =>
          { result := .error e, began := false, entriesAttempted := 0,
            ended := false }
      | .ok () => encodeDictPairsLoop o.endObject o.entries 0 := rfl

theorem encodeDictPairs_begin_failure (o : DictPairsObs) (e : SourceError)
    (h : o.beginObject = .error e) :
    (encodeDictPairsSource o).result = .error e ∧
      (encodeDictPairsSource o).began = false ∧
      (encodeDictPairsSource o).entriesAttempted = 0 ∧
      (encodeDictPairsSource o).ended = false := by
  simp [encodeDictPairsSource, h]

theorem encodeDictPairs_empty_ok (o : DictPairsObs) (hbeg : o.beginObject = .ok ())
    (hents : o.entries = []) (hend : o.endObject = .ok ()) :
    (encodeDictPairsSource o).result = .ok () ∧
      (encodeDictPairsSource o).began = true ∧
      (encodeDictPairsSource o).entriesAttempted = 0 ∧
      (encodeDictPairsSource o).ended = true := by
  simp [encodeDictPairsSource, encodeDictPairsLoop, hbeg, hents, hend]

theorem encodeDictPairs_empty_end_failure (o : DictPairsObs) (e : SourceError)
    (hbeg : o.beginObject = .ok ()) (hents : o.entries = [])
    (hend : o.endObject = .error e) :
    (encodeDictPairsSource o).result = .error e ∧
      (encodeDictPairsSource o).began = true ∧
      (encodeDictPairsSource o).entriesAttempted = 0 ∧
      (encodeDictPairsSource o).ended = false := by
  simp [encodeDictPairsSource, encodeDictPairsLoop, hbeg, hents, hend]

private theorem encodeDictPairsLoop_prefix_ok_failure
    (endObject : Except SourceError Unit) (e : SourceError)
    (n done : Nat) :
    encodeDictPairsLoop endObject (List.replicate n (.ok ()) ++ [.error e]) done =
      { result := .error e, began := true,
        entriesAttempted := done + n + 1, ended := false } := by
  induction n generalizing done with
  | zero => simp [encodeDictPairsLoop]
  | succ n ih =>
      rw [List.replicate_succ]
      simp [encodeDictPairsLoop, ih (done + 1), Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]

theorem encodeDictPairs_entry_failure (o : DictPairsObs) (e : SourceError)
    (n : Nat) (hbeg : o.beginObject = .ok ())
    (hents : o.entries = List.replicate n (.ok ()) ++ [.error e]) :
    (encodeDictPairsSource o).result = .error e ∧
      (encodeDictPairsSource o).began = true ∧
      (encodeDictPairsSource o).entriesAttempted = n + 1 ∧
      (encodeDictPairsSource o).ended = false := by
  simp [encodeDictPairsSource, hbeg, hents,
    encodeDictPairsLoop_prefix_ok_failure]

private theorem encodeDictPairsLoop_all_ok
    (endObject : Except SourceError Unit) (n done : Nat) :
    encodeDictPairsLoop endObject (List.replicate n (.ok ())) done =
      (match endObject with
       | .error e =>
           { result := .error e, began := true,
             entriesAttempted := done + n, ended := false }
       | .ok () =>
           { result := .ok (), began := true,
             entriesAttempted := done + n, ended := true }) := by
  induction n generalizing done with
  | zero => cases endObject <;> simp [encodeDictPairsLoop]
  | succ n ih =>
      rw [List.replicate_succ]
      simp [encodeDictPairsLoop, ih (done + 1), Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]

theorem encodeDictPairs_all_ok (o : DictPairsObs) (n : Nat)
    (hbeg : o.beginObject = .ok ())
    (hents : o.entries = List.replicate n (.ok ()))
    (hend : o.endObject = .ok ()) :
    (encodeDictPairsSource o).result = .ok () ∧
      (encodeDictPairsSource o).began = true ∧
      (encodeDictPairsSource o).entriesAttempted = n ∧
      (encodeDictPairsSource o).ended = true := by
  simp [encodeDictPairsSource, hbeg, hents, encodeDictPairsLoop_all_ok, hend]

/-! ## Non-vacuity witnesses -/

private def okRefill : Nat → Except SourceError Unit := fun _ => .ok ()

theorem witness_encodeEntryTextCompact :
    let o : EntryTextObs :=
      { scalarRoom := 64, bodyLen := 3, room := 10, refill := okRefill,
        first := true, putKey := .ok (), roomAfterKey := 64,
        writeItem := .ok () }
    (encodeEntryTextCompactSource o).result = .ok () ∧
      (encodeEntryTextCompactSource o).firstOut = false ∧
      (encodeEntryTextCompactSource o).commaWritten = false := by
  simp [encodeEntryTextCompactSource, addUsize, usizeMax, okRefill]

theorem witness_encodeEntryTextIndented :
    let o : EntryTextIndentedObs :=
      { scalarRoom := 64, bodyLen := 3, depth := 2, room := 10,
        refill := okRefill, first := false, putKey := .ok (),
        roomAfterKey := 65, writeItem := .ok () }
    (encodeEntryTextIndentedSource o).result = .ok () ∧
      (encodeEntryTextIndentedSource o).commaWritten = true ∧
      (encodeEntryTextIndentedSource o).newlineWritten = true ∧
      (encodeEntryTextIndentedSource o).spacesWritten = true ∧
      (encodeEntryTextIndentedSource o).hasItemsIndex = 1 ∧
      (encodeEntryTextIndentedSource o).spaceWritten = true := by
  simp [encodeEntryTextIndentedSource, addUsize, usizeMax, okRefill]

private def witnessIndentedItemOutcome : IndentedListItemOutcome :=
  { itemResult := Except.ok (), commaWritten := false,
    newlineWritten := true, spacesWritten := true, hasItemsSet := true,
    hasItemsIndex := 0 }

theorem witness_writeIndentedList :
    let item : IndentedListItemObs :=
      { room := 10, refill := okRefill, writeItem := .ok () }
    (writeIndentedListSource 64 1 0 [item]).result = .ok () ∧
      (writeIndentedListSource 64 1 0 [item]).itemOutcomes.length = 1 ∧
      (writeIndentedListSource 64 1 0 [item]).itemOutcomes.head? =
        some witnessIndentedItemOutcome := by
  simp [writeIndentedListSource, indentedListNeed, indentedListItemStart,
    witnessIndentedItemOutcome, okRefill]

theorem witness_encodeDictPairs :
    let o : DictPairsObs :=
      { beginObject := .ok (),
        entries := [.ok (), .ok ()], endObject := .ok () }
    (encodeDictPairsSource o).result = .ok () ∧
      (encodeDictPairsSource o).began = true ∧
      (encodeDictPairsSource o).entriesAttempted = 2 ∧
      (encodeDictPairsSource o).ended = true := by
  simp [encodeDictPairsSource, encodeDictPairsLoop]

#print axioms encoderEntry_pin_shape
#print axioms encodeEntryTextCompact_source_denotation
#print axioms encodeEntryTextCompact_overflow
#print axioms encodeEntryTextCompact_refill_failure
#print axioms encodeEntryTextCompact_first_true
#print axioms encodeEntryTextCompact_first_false
#print axioms encodeEntryTextCompact_key_failure
#print axioms encodeEntryTextCompact_second_refill_failure
#print axioms encodeEntryTextIndented_overflow
#print axioms encodeEntryTextIndented_refill_failure
#print axioms encodeEntryTextIndented_first_true
#print axioms encodeEntryTextIndented_first_false
#print axioms encodeEntryTextIndented_key_failure
#print axioms encodeEntryTextIndented_second_refill_failure
#print axioms writeIndentedListSource_cons_ok
#print axioms writeIndentedListSource_cons_refill_failure
#print axioms writeIndentedListSource_cons_write_failure
#print axioms writeIndentedListSource_nil
#print axioms encodeDictPairs_source_denotation
#print axioms encodeDictPairs_begin_failure
#print axioms encodeDictPairs_empty_ok
#print axioms encodeDictPairs_empty_end_failure
#print axioms encodeDictPairs_entry_failure
#print axioms encodeDictPairs_all_ok
#print axioms witness_encodeEntryTextCompact
#print axioms witness_encodeEntryTextIndented
#print axioms witness_writeIndentedList
#print axioms witness_encodeDictPairs

end Zjson.Theory.ZigSubset.Encoder
