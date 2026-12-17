/-
# ProbeBattery: an evaluation probe over the agreement statements

A build-time probe battery kept with the module. For a battery of documents it
prints, per document, the `walkFull` result on the witness state/input, the
reference `parseBytes` result at `Limits.default`, and the booleans that the
three agreement statements need:

* class agreement: model `ok` iff reference `ok`; model `invalid` implies a
  reference `invalid`; model `limit` implies reference `depthExceeded`; model
  `aborted` never occurs;
* on a shared `ok`: model tape equals the packed reference tokens, model count
  equals the reference token count, model error is the public success record,
  and the refusal slot is empty.

Every field is the `Repr` text flattened onto one line. Reference results elide
the tape's input bytes (they are the document itself). No `decide` is used,
only `#eval`.
-/
import Zjson.ParserProof.ReferenceFull.Refutations

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.ReferenceFull.ProbeBattery

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull

/-! ## Helpers -/

/-- ASCII document bytes. -/
def ascii (x : String) : List Nat := x.toList.map (fun c => c.toNat)

/-- Flatten `Repr`'s pretty-printer output onto one line. -/
def flat (f : Std.Format) : String :=
  (toString f).replace "\n" " "

def refOkP : ParseResult → Bool
  | .ok _ => true
  | .error _ => false

def refInvP : ParseResult → Bool
  | .error (.invalid _) => true
  | _ => false

def refDepthP : ParseResult → Bool
  | .error .depthExceeded => true
  | _ => false

def isOk : LoadsResult → Bool
  | .ok => true
  | _ => false

def isInv : LoadsResult → Bool
  | .invalid => true
  | _ => false

def isLim : LoadsResult → Bool
  | .limit => true
  | _ => false

def isAb : LoadsResult → Bool
  | .aborted => true
  | _ => false

/-- The reference side of a row, with the tape's source bytes elided. -/
def refView : ParseResult → String
  | .ok tape => s!"ok(tokens={flat (repr tape.tokens)})"
  | .error e => s!"error({flat (repr e)})"

/-- Class agreement of the first candidate. -/
def classMatch (w : FullOut) (ref : ParseResult) : Bool :=
  (refOkP ref == isOk w.res) &&
  (!isInv w.res || refInvP ref) &&
  (!isLim w.res || refDepthP ref) &&
  !isAb w.res

/-- The second candidate's fields, meaningful only when both sides are `ok`. -/
def extraOk (w : FullOut) (ref : ParseResult) : Bool :=
  match ref with
  | .ok tape =>
      if isOk w.res then
        (w.state.tape == packedTokens tape.tokens) &&
        (w.state.count == tape.tokens.length) &&
        (w.state.error == some ({ result := .ok, reason := .none, offset := 0 } : LoadsError)) &&
        (w.state.refusal == (none : Option Zjson.ParserProof.Core.Refusal))
      else true
  | .error _ => true

/-- One probe row: the printed line and its overall boolean. -/
def probeRow (p : String × List Nat) : String × Bool :=
  let (name, doc) := p
  let w := walkFull (refInput doc doc.length) (refState doc)
  let ref := parseBytes Limits.default (bytesOf doc)
  let cm := classMatch w ref
  let extras :=
    match ref with
    | .ok tape =>
        if isOk w.res then
          let tapeM := w.state.tape == packedTokens tape.tokens
          let countM := w.state.count == tape.tokens.length
          let errM := w.state.error ==
            some ({ result := .ok, reason := .none, offset := 0 } : LoadsError)
          let refM := w.state.refusal == (none : Option Zjson.ParserProof.Core.Refusal)
          s!" tape={tapeM} count={countM} err={errM} refusal={refM}"
        else " tape=- count=- err=- refusal=-"
    | .error _ => " tape=- count=- err=- refusal=-"
  let good := cm && extraOk w ref
  let line :=
    s!"[{name}] model={flat (repr w.res)} tape={flat (repr w.state.tape)} " ++
    s!"err={flat (repr w.state.error)} count={w.state.count} " ++
    s!"refusal={flat (repr w.state.refusal)} | ref={refView ref} | " ++
    s!"class={cm}{extras} | row={good}"
  (line, good)

/-! ## The battery -/

def docs : List (String × List Nat) :=
  [ ("true", ascii "true"),
    ("truex", ascii "truex"),
    ("tru", ascii "tru"),
    ("false", ascii "false"),
    ("null", ascii "null"),
    ("1", ascii "1"),
    ("12", ascii "12"),
    ("1 2", ascii "1 2"),
    ("1  2", ascii "1  2"),
    ("01", ascii "01"),
    ("-", ascii "-"),
    ("-0", ascii "-0"),
    ("1.", ascii "1."),
    ("1e", ascii "1e"),
    ("1e3", ascii "1e3"),
    ("1.5e-3", ascii "1.5e-3"),
    ("space", ascii " "),
    ("spaces", ascii "  "),
    ("empty", []),
    ("[]", ascii "[]"),
    ("[ ]", ascii "[ ]"),
    ("[1]", ascii "[1]"),
    ("[1,2]", ascii "[1,2]"),
    ("[1, 2]", ascii "[1, 2]"),
    ("[1 ]", ascii "[1 ]"),
    ("[1,]", ascii "[1,]"),
    ("[[]]", ascii "[[]]"),
    ("[[1],[2]]", ascii "[[1],[2]]"),
    ("{}", ascii "{}"),
    ("{\"a\":1}", ascii "{\"a\":1}"),
    ("{\"a\" : 1}", ascii "{\"a\" : 1}"),
    ("{\"a\"}", ascii "{\"a\"}"),
    ("{\"a\":1,}", ascii "{\"a\":1,}"),
    ("{\"a\":1,\"b\":[2]}", ascii "{\"a\":1,\"b\":[2]}"),
    ("{\"a\":{\"b\":[]}}", ascii "{\"a\":{\"b\":[]}}"),
    ("{1:2}", ascii "{1:2}"),
    ("\"abc\"", ascii "\"abc\""),
    ("\"\"", ascii "\"\""),
    ("\"a\\\"b\"", ascii "\"a\\\"b\""),
    ("\"\\u0041\"", ascii "\"\\u0041\""),
    ("\"\\uD834\\uDD1E\"", ascii "\"\\uD834\\uDD1E\""),
    ("\"\\q\"", ascii "\"\\q\""),
    ("\"\\uZZZZ\"", ascii "\"\\uZZZZ\""),
    ("unterminated", ascii "\"abc"),
    ("bom", [0xEF, 0xBB, 0xBF]),
    ("bom1", [0xEF, 0xBB, 0xBF, 0x31]),
    ("129-open", List.replicate 129 0x5B),
    ("100-deep", List.replicate 100 0x5B ++ List.replicate 100 0x5D),
    ("129-deep", List.replicate 129 0x5B ++ List.replicate 129 0x5D) ]

def rows : List (String × Bool) := docs.map probeRow

/-! ## Evaluation -/

#eval do
  for (line, _) in rows do
    IO.println line
  IO.println s!"FALSE-ROWS: {repr (rows.filterMap (fun (line, good) => if good then none else some line))}"

end Zjson.ParserProof.ReferenceFull.ProbeBattery
