/-
# C4/C5 PyJson construction relation

`Zjson.CPython.PyJson` states the object-graph-to-`Json.Value` relation
(`Denote`) and its codec consequences (`Encodable`, `Decodable`).  The Python
materializer model in `Zjson.Python.Dumps` abstracts its object tree as
`Python.PyValue` and denotes it as `Dumps.toJson`.  This module joins those two
relations through the same `JsonCodec.Value` carrier:

* `floatRenderersOfText` lifts a `CPython.FloatText` interface to the
  `Dumps.FloatRenderers` record, so the float renderer of both denotations is
  the same function;
* `pyValueValue` is the resulting `PyValue → Value` denotation;
* `PyJsonConstruction` records a graph `x` whose `Denote` matches a
  `pyValueValue` carrier, and `PyValueConstruction` records the same for a
  `Python.PyValue` directly;
* the theorems below expose the proved encoder round-trip and UTF-8 facts
  already available from C5 and D2/N1.

No C4 source-construction theorem for the shipped Zig builder is claimed here:
the builder's CPython calls and the parser source walls remain the explicit
boundaries in `Zjson.Integration.Walls` and the builder path contracts in
`Zjson.Python.BuilderPath`.
-/
import Zjson.CPython.PyJson
import Zjson.Python.Dumps
import Zjson.Python.DumpsLaws
import Zjson.ParserProof.ModelFused.Laws
import Zjson.ParserProof.ModelFused.Utf8Bridge

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Integration

open LeanLLVM.JSON

/-- Lift the CPython float-text interface to the pure encoder's renderer
record.  Only `valueText` is consulted by `Dumps.toJson`; `scientific`,
`valueText` and `keyText` all use `ft.render`, while `shortForm` deliberately
returns `none`.  No short-form or policy claim is made here (those policies
live in `EncoderFloatSource` and `DumpsLaws`). -/
def floatRenderersOfText (ft : Zjson.CPython.FloatText) :
    Zjson.Python.Dumps.FloatRenderers :=
  { scientific := ft.render
    shortForm := fun _ => none
    valueText := ft.render
    keyText := ft.render }

/-- The `JsonCodec.Value` denoted by a `Python.PyValue` under a CPython
float-text interface: exactly `Dumps.toJson` with the lifted renderer. -/
def pyValueValue (ft : Zjson.CPython.FloatText)
    (v : Zjson.Python.PyValue) : Value :=
  Zjson.Python.Dumps.toJson (floatRenderersOfText ft) v

/-- A `PyJson` graph that satisfies the C5 supported graph invariant and
denotes a value.  This is the construction record C4's builder must establish;
the fields are the existing C5 relation, not a new axiom. -/
structure PyJsonConstruction (ft : Zjson.CPython.FloatText)
    (x : Zjson.CPython.PyJson) (v : Value) : Prop where
  graphOk : x.GraphOk
  denotes : Zjson.CPython.Denote ft x.heap x.root v
  valueEncodable : Zjson.JsonCodec.Encodable v
  codecRoundTrip : Zjson.JsonCodec.decode (Zjson.JsonCodec.encode v) = some v

/-- Construct the C5 relation from the existing `CPython.Encodable` bundle. -/
theorem pyJsonConstruction_of_encodable {ft : Zjson.CPython.FloatText}
    {x : Zjson.CPython.PyJson} {v : Value}
    (h : Zjson.CPython.Encodable ft x v) : PyJsonConstruction ft x v :=
  { graphOk := h.graphOk
    denotes := h.denotes
    valueEncodable := h.encodable
    codecRoundTrip := Zjson.CPython.Encodable.decode_encode h }

theorem PyJsonConstruction.encodable {ft : Zjson.CPython.FloatText}
    {x : Zjson.CPython.PyJson} {v : Value}
    (h : PyJsonConstruction ft x v) : Zjson.CPython.Encodable ft x v :=
  { graphOk := h.graphOk, denotes := h.denotes }

/-- The shipped-policy document for a constructed graph's value decodes back
to that value. -/
theorem PyJsonConstruction.decode_encodeShipped
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson}
    {v : Value} (h : PyJsonConstruction ft x v) :
    Zjson.JsonCodec.decode
        (Zjson.Python.Dumps.encodeShipped v) = some v :=
  Zjson.Python.DumpsLaws.S12.decode_encodeShipped v h.valueEncodable

/-- The parser model accepts the shipped-policy document of a constructed
graph's value when its nesting depth fits the fused parser's limit. -/
theorem PyJsonConstruction.parses_back
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson}
    {v : Value} (h : PyJsonConstruction ft x v)
    (hdepth : Value.depth v ≤ Zjson.ParserProof.ModelFused.maxDepth) :
    Zjson.ParserProof.ModelFused.entry
        (Zjson.Python.Dumps.encodeShipped v) = .ok v :=
  (Zjson.ParserProof.ModelFused.entry_vs_reference_holds
      (Zjson.Python.Dumps.encodeShipped v) v).mpr
    ⟨h.decode_encodeShipped, hdepth⟩

/-- The transported value of a constructed graph is UTF-8 text. -/
theorem PyJsonConstruction.utf8
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson}
    {v : Value} (h : PyJsonConstruction ft x v) :
    Utf8Chars (Zjson.Python.Dumps.encodeShipped v) :=
  (Zjson.ParserProof.ModelFused.strictUtf8Iff _).mp
    (Zjson.ParserProof.ModelFused.strictUtf8_of_strictText
      (Zjson.Python.DumpsLaws.S12.strictText_encodeShipped v h.valueEncodable))

/-- A `Python.PyValue` tree matched by a C5 graph: the graph's `Denote`
equals the tree's lifted `toJson` denotation. -/
structure PyValueConstruction (ft : Zjson.CPython.FloatText)
    (x : Zjson.CPython.PyJson) (pv : Zjson.Python.PyValue) : Prop where
  graphOk : x.GraphOk
  denotes : Zjson.CPython.Denote ft x.heap x.root (pyValueValue ft pv)

theorem pyValueConstruction_of_encodable {ft : Zjson.CPython.FloatText}
    {x : Zjson.CPython.PyJson} {pv : Zjson.Python.PyValue}
    (h : Zjson.CPython.Encodable ft x (pyValueValue ft pv)) :
    PyValueConstruction ft x pv :=
  { graphOk := h.graphOk, denotes := h.denotes }

theorem pyValueConstruction_of_pyJsonConstruction
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson}
    {pv : Zjson.Python.PyValue}
    (h : PyJsonConstruction ft x (pyValueValue ft pv)) :
    PyValueConstruction ft x pv :=
  { graphOk := h.graphOk, denotes := h.denotes }

theorem PyValueConstruction.pyJsonConstruction
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson}
    {pv : Zjson.Python.PyValue} (h : PyValueConstruction ft x pv) :
    PyJsonConstruction ft x (pyValueValue ft pv) :=
  pyJsonConstruction_of_encodable
    { graphOk := h.graphOk, denotes := h.denotes }

theorem PyValueConstruction.valueEncodable
    {ft : Zjson.CPython.FloatText} {x : Zjson.CPython.PyJson}
    {pv : Zjson.Python.PyValue} (h : PyValueConstruction ft x pv) :
    Zjson.JsonCodec.Encodable (pyValueValue ft pv) :=
  Zjson.CPython.Denote.encodable h.graphOk h.denotes

/-- The pure encoder denotation of a round-trippable tree is encodable. -/
theorem pyValue_encodable_of_roundTrips (ft : Zjson.CPython.FloatText)
    (pv : Zjson.Python.PyValue)
    (hr : Zjson.Python.Dumps.RoundTrips pv) :
    Zjson.JsonCodec.Encodable (pyValueValue ft pv) :=
  Zjson.Python.DumpsLaws.toJson_encodable (floatRenderersOfText ft) pv hr
    (fun f hf => by
      simpa [floatRenderersOfText] using ft.rfc f hf)

theorem pyValue_decode_encodeShipped (ft : Zjson.CPython.FloatText)
    (pv : Zjson.Python.PyValue)
    (hr : Zjson.Python.Dumps.RoundTrips pv) :
    Zjson.JsonCodec.decode
        (Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv)) =
      some (pyValueValue ft pv) :=
  Zjson.Python.DumpsLaws.S12.decode_encodeShipped (pyValueValue ft pv)
    (pyValue_encodable_of_roundTrips ft pv hr)

theorem pyValue_roundTrips_parses_back (ft : Zjson.CPython.FloatText)
    (pv : Zjson.Python.PyValue)
    (hr : Zjson.Python.Dumps.RoundTrips pv)
    (hdepth : Value.depth (pyValueValue ft pv) ≤
      Zjson.ParserProof.ModelFused.maxDepth) :
    Zjson.ParserProof.ModelFused.entry
        (Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv)) =
      .ok (pyValueValue ft pv) :=
  (Zjson.ParserProof.ModelFused.entry_vs_reference_holds
      (Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv))
      (pyValueValue ft pv)).mpr
    ⟨pyValue_decode_encodeShipped ft pv hr, hdepth⟩

/-- The compact encoder's bytes for a round-trippable tree are the
`encodeShipped` bytes of its lifted denotation. -/
theorem pyValue_encodePyValue_eq_encodeShipped
    (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue)
    (bs : Bytes)
    (hok : Zjson.Python.Dumps.encodePyValue
        (floatRenderersOfText ft) Zjson.Python.Dumps.Options.compact pv =
      .ok bs) :
    bs = Zjson.Python.Dumps.encodeShipped (pyValueValue ft pv) :=
  Zjson.Python.DumpsLaws.encodePyValue_eq_encodeShipped
    (floatRenderersOfText ft) pv bs hok

/-- A successful compact walk of a round-trippable tree decodes to its lifted
denotation. -/
theorem pyValue_dumps_roundtrip
    (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue)
    (hr : Zjson.Python.Dumps.RoundTrips pv) (bs : Bytes)
    (hok : Zjson.Python.Dumps.encodePyValue
        (floatRenderersOfText ft) Zjson.Python.Dumps.Options.compact pv =
      .ok bs) :
    Zjson.JsonCodec.decode bs = some (pyValueValue ft pv) :=
  Zjson.Python.DumpsLaws.dumps_roundtrip (floatRenderersOfText ft) pv hr
    (fun f hf => by
      simpa [floatRenderersOfText] using ft.rfc f hf)
    bs hok

end Zjson.Integration
