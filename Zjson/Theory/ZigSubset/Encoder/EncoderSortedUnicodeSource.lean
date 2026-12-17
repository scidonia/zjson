/-
Source-level denotation for `encodeSortedUnicodeOrdered` in
`python/src/zigolean_json_ext.zig`.

The slice is pinned by exact text and SHA-256 digest.  The model follows the
source pre-scan in entry order: absent values and keys are skipped, a missing
`unicodeSpan` is `PyFailure`, and the first adjacent pair whose span is
strictly less than the previous span returns `false` without emitting or
calling `endObjectAt`.  An ordered scan then emits every present key/value pair
in the indent or compact mode, propagating the first writer or `unicodeSpan`
error, and only then calls `endObjectAt` and returns `true`.  The span
comparator is the proved `SliceLessThanSource` model; entry writers,
`unicodeSpan`, and `endObjectAt` remain observed call-boundary outcomes.

`Encoder.Checks` verifies the pinned source anchor and digest shape.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.Theory.ZigSubset.Encoder.SliceLessThanSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

/-! ## Pinned source slice -/

/-- Exact text of `encodeSortedUnicodeOrdered` (`python/src/zigolean_json_ext.zig:4048-4085`),
sha256 `c49e29ab829526db53d607ad83b09d30feb975a385a50f83def4121190aba9f7`. -/
def encodeSortedUnicodeOrderedSourceText : String :=
  "fn encodeSortedUnicodeOrdered(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    entries: [*]PyDictUnicodeEntry,\n" ++
  "    entry_count: usize,\n" ++
  ") EncodeFailure!bool {\n" ++
  "    var prev: []const u8 = \"\";\n" ++
  "    var have_prev = false;\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i < entry_count) : (i += 1) {\n" ++
  "        const value = entries[i].me_value orelse continue;\n" ++
  "        _ = value;\n" ++
  "        const key = entries[i].me_key orelse continue;\n" ++
  "        const span = unicodeSpan(key) orelse return error.PyFailure;\n" ++
  "        if (have_prev and json_encode.sliceLessThan(span, prev)) return false;\n" ++
  "        prev = span;\n" ++
  "        have_prev = true;\n" ++
  "    }\n" ++
  "    var first = true;\n" ++
  "    i = 0;\n" ++
  "    if (ctx.enc.opts.indent_2) {\n" ++
  "        while (i < entry_count) : (i += 1) {\n" ++
  "            const value = entries[i].me_value orelse continue;\n" ++
  "            const key = entries[i].me_key orelse continue;\n" ++
  "            const span = unicodeSpan(key) orelse return error.PyFailure;\n" ++
  "            try encodeEntryTextIndented(ctx, c, &first, span, value);\n" ++
  "        }\n" ++
  "    } else {\n" ++
  "        while (i < entry_count) : (i += 1) {\n" ++
  "            const value = entries[i].me_value orelse continue;\n" ++
  "            const key = entries[i].me_key orelse continue;\n" ++
  "            const span = unicodeSpan(key) orelse return error.PyFailure;\n" ++
  "            try encodeEntryTextCompact(ctx, c, &first, span, value);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    try ctx.enc.endObjectAt(c, true);\n" ++
  "    return true;\n" ++
  "}\n"

def encodeSortedUnicodeOrderedSha256 : String :=
  "c49e29ab829526db53d607ad83b09d30feb975a385a50f83def4121190aba9f7"

theorem encodeSortedUnicodeOrdered_pin_shape :
    encodeSortedUnicodeOrderedSha256.length = 64 := by decide

/-! ## Model -/

/-- Per-entry observations for the ordered-unicode fast path. -/
structure SortedUnicodeEntryObs where
  value : Option Nat
  key : Option Nat
  span : Option (List UInt8)
deriving Repr, DecidableEq

/-- Abstract observations for `encodeSortedUnicodeOrdered`. -/
structure SortedUnicodeObs where
  entryCount : Nat
  entryAt : Nat → SortedUnicodeEntryObs
  indent2 : Bool
  writeIndented : List UInt8 → Nat → Except SourceError Unit
  writeCompact : List UInt8 → Nat → Except SourceError Unit
  endObject : Except SourceError Unit

/-- Outcome of the pre-scan pass. -/
inductive SortedPreScan
  | error (e : SourceError)
  | unsorted
  | sorted
deriving Repr, DecidableEq

/-- Observable result of `encodeSortedUnicodeOrdered`. -/
structure SortedUnicodeOutcome where
  result : Except SourceError Bool
  preScan : SortedPreScan
  emitted : Nat
  endCalled : Bool
  indentUsed : Bool
deriving Repr

private structure SortedEmitResult where
  result : Except SourceError Unit
  endCalled : Bool
  emitted : Nat
deriving Repr

/-- The pre-scan loop over the entry indices in order. -/
def sortedUnicodeScan (o : SortedUnicodeObs) :
    Option (List UInt8) → List Nat → SortedPreScan
  | _, [] => .sorted
  | prev, i :: rest =>
      let e := o.entryAt i
      match e.value with
      | none => sortedUnicodeScan o prev rest
      | some _ =>
          match e.key with
          | none => sortedUnicodeScan o prev rest
          | some _ =>
              match e.span with
              | none => .error .pyFailure
              | some span =>
                  match prev with
                  | none => sortedUnicodeScan o (some span) rest
                  | some p =>
                      if sliceLessThanSource span p then .unsorted
                      else sortedUnicodeScan o (some span) rest

/-- The emission loop over the entry indices in order. -/
private def sortedUnicodeEmit (o : SortedUnicodeObs) (indent : Bool) :
    Nat → List Nat → SortedEmitResult
  | n, [] => { result := o.endObject, endCalled := true, emitted := n }
  | n, i :: rest =>
      let e := o.entryAt i
      match e.value with
      | none => sortedUnicodeEmit o indent n rest
      | some v =>
          match e.key with
          | none => sortedUnicodeEmit o indent n rest
          | some _ =>
              match e.span with
              | none => { result := .error .pyFailure, endCalled := false,
                          emitted := n }
              | some span =>
                  match (if indent then o.writeIndented span v
                         else o.writeCompact span v) with
                  | .error err =>
                      { result := .error err, endCalled := false,
                        emitted := n }
                  | .ok () =>
                      sortedUnicodeEmit o indent (n + 1) rest

/-- Exact branch model of `encodeSortedUnicodeOrdered`. -/
def encodeSortedUnicodeOrderedSource (o : SortedUnicodeObs) :
    SortedUnicodeOutcome :=
  match sortedUnicodeScan o none (List.range o.entryCount) with
  | .error e =>
      { result := .error e, preScan := .error e, emitted := 0,
        endCalled := false, indentUsed := false }
  | .unsorted =>
      { result := .ok false, preScan := .unsorted, emitted := 0,
        endCalled := false, indentUsed := false }
  | .sorted =>
      let em := sortedUnicodeEmit o o.indent2 0 (List.range o.entryCount)
      { result := match em.result with
          | .error e => .error e
          | .ok () => .ok true,
        preScan := .sorted,
        emitted := em.emitted,
        endCalled := em.endCalled,
        indentUsed := o.indent2 }

theorem encodeSortedUnicodeOrdered_source_denotation (o : SortedUnicodeObs) :
    encodeSortedUnicodeOrderedSource o =
      (match sortedUnicodeScan o none (List.range o.entryCount) with
       | .error e =>
           { result := .error e, preScan := .error e, emitted := 0,
             endCalled := false, indentUsed := false }
       | .unsorted =>
           { result := .ok false, preScan := .unsorted, emitted := 0,
             endCalled := false, indentUsed := false }
       | .sorted =>
           let em := sortedUnicodeEmit o o.indent2 0 (List.range o.entryCount)
           { result := match em.result with
               | .error e => .error e
               | .ok () => .ok true,
             preScan := .sorted,
             emitted := em.emitted,
             endCalled := em.endCalled,
             indentUsed := o.indent2 }) := by
  rfl

theorem encodeSortedUnicodeOrdered_unsorted (o : SortedUnicodeObs)
    (h : sortedUnicodeScan o none (List.range o.entryCount) = .unsorted) :
    (encodeSortedUnicodeOrderedSource o).result = .ok false ∧
      (encodeSortedUnicodeOrderedSource o).preScan = .unsorted ∧
      (encodeSortedUnicodeOrderedSource o).emitted = 0 ∧
      (encodeSortedUnicodeOrderedSource o).endCalled = false ∧
      (encodeSortedUnicodeOrderedSource o).indentUsed = false := by
  simp [encodeSortedUnicodeOrderedSource, h]

private theorem sortedUnicodeEmit_no_end_of_error_on_ok_end
    (o : SortedUnicodeObs) (indent : Bool) (e : SourceError) :
    ∀ (n : Nat) (l : List Nat),
      o.endObject = .ok () →
      (sortedUnicodeEmit o indent n l).result = .error e →
      (sortedUnicodeEmit o indent n l).endCalled = false := by
  intro n l
  induction l generalizing n with
  | nil =>
      intro hend hem
      simp [sortedUnicodeEmit, hend] at hem
  | cons i rest ih =>
      intro hend hem
      cases hv : (o.entryAt i).value with
      | none =>
          simp [sortedUnicodeEmit, hv] at hem ⊢
          exact ih n hend hem
      | some v =>
          cases hk : (o.entryAt i).key with
          | none =>
              simp [sortedUnicodeEmit, hv, hk] at hem ⊢
              exact ih n hend hem
          | some _ =>
              cases hs : (o.entryAt i).span with
              | none =>
                  simp [sortedUnicodeEmit, hv, hk, hs] at hem ⊢
              | some span =>
                  cases hw : (if indent then o.writeIndented span v
                              else o.writeCompact span v) with
                  | error err =>
                      simp [sortedUnicodeEmit, hv, hk, hs, hw] at hem ⊢
                  | ok _ =>
                      simp [sortedUnicodeEmit, hv, hk, hs, hw] at hem ⊢
                      exact ih (n + 1) hend hem

theorem encodeSortedUnicodeOrdered_no_end_on_error (o : SortedUnicodeObs)
    (e : SourceError)
    (hpre : sortedUnicodeScan o none (List.range o.entryCount) = .sorted)
    (hend : o.endObject = .ok ())
    (hem : (sortedUnicodeEmit o o.indent2 0
      (List.range o.entryCount)).result = .error e) :
    (encodeSortedUnicodeOrderedSource o).result = .error e ∧
      (encodeSortedUnicodeOrderedSource o).endCalled = false := by
  have hno := sortedUnicodeEmit_no_end_of_error_on_ok_end o o.indent2 e 0
    (List.range o.entryCount) hend hem
  unfold encodeSortedUnicodeOrderedSource
  simp only [hpre]
  simp [hem, hno]

/-! ## Non-vacuity witnesses -/

private def swappedEntryAt : Nat → SortedUnicodeEntryObs := fun i =>
  if i = 0 then
    { value := some 10, key := some 1, span := some [98] }
  else
    { value := some 20, key := some 2, span := some [97] }

private def skippedEntryAt : Nat → SortedUnicodeEntryObs := fun i =>
  if i = 0 then
    { value := none, key := some 1, span := some [97] }
  else
    { value := some 20, key := some 2, span := some [97] }

private def missingSpanEntryAt : Nat → SortedUnicodeEntryObs := fun _ =>
  { value := some 10, key := some 1, span := none }

private theorem sliceLessThan_97_98 :
    sliceLessThanSource [97] [98] = true := by decide

private theorem sliceLessThan_98_97 :
    sliceLessThanSource [98] [97] = false := by decide

private theorem range_two : List.range 2 = [0, 1] := by decide

theorem witness_encodeSortedUnicodeOrdered :
    let ordered : SortedUnicodeObs :=
      { entryCount := 2,
        entryAt := fun i =>
          if i = 0 then
            { value := some 10, key := some 1, span := some [97] }
          else
            { value := some 20, key := some 2, span := some [98] },
        indent2 := false,
        writeIndented := fun _ _ => .ok (),
        writeCompact := fun _ _ => .ok (),
        endObject := .ok () }
    let swapped := { ordered with entryAt := swappedEntryAt }
    let skipped := { ordered with entryAt := skippedEntryAt }
    let missingSpan := { ordered with entryCount := 1, entryAt := missingSpanEntryAt }
    let failingWriter := { ordered with writeCompact := fun _ _ => .error .depthExceeded }
    let indented := { ordered with indent2 := true }
    (encodeSortedUnicodeOrderedSource ordered).result = .ok true ∧
      (encodeSortedUnicodeOrderedSource ordered).preScan = .sorted ∧
      (encodeSortedUnicodeOrderedSource ordered).emitted = 2 ∧
      (encodeSortedUnicodeOrderedSource ordered).endCalled = true ∧
      (encodeSortedUnicodeOrderedSource ordered).indentUsed = false ∧
      (encodeSortedUnicodeOrderedSource swapped).result = .ok false ∧
      (encodeSortedUnicodeOrderedSource swapped).emitted = 0 ∧
      (encodeSortedUnicodeOrderedSource swapped).endCalled = false ∧
      (encodeSortedUnicodeOrderedSource skipped).result = .ok true ∧
      (encodeSortedUnicodeOrderedSource missingSpan).result = .error .pyFailure ∧
      (encodeSortedUnicodeOrderedSource failingWriter).result = .error .depthExceeded ∧
      (encodeSortedUnicodeOrderedSource failingWriter).endCalled = false ∧
      (encodeSortedUnicodeOrderedSource indented).indentUsed = true ∧
      (encodeSortedUnicodeOrderedSource indented).result = .ok true := by
  simp [encodeSortedUnicodeOrderedSource, sortedUnicodeScan, sortedUnicodeEmit,
    swappedEntryAt, skippedEntryAt, missingSpanEntryAt,
    sliceLessThan_97_98, sliceLessThan_98_97, range_two]

#print axioms encodeSortedUnicodeOrdered_pin_shape
#print axioms encodeSortedUnicodeOrdered_source_denotation
#print axioms encodeSortedUnicodeOrdered_unsorted
#print axioms encodeSortedUnicodeOrdered_no_end_on_error
#print axioms witness_encodeSortedUnicodeOrdered

end Zjson.Theory.ZigSubset.Encoder
