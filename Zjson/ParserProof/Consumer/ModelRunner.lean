/-
The model side of the kernel consumer differential.

Each case is a JSON document and a declared class. The runner byte-reads the
document from the file, stages it with the model's stage-1 entry array
(`Stage1.entryArray`), and runs the full walk model (`ModelFull.walkFull`) on the
model's own phase state. Every tape word the run emits is a `packedWord` push,
so the writer contract's word is the one observed.

One observation line per case, tab separated, in the grammar the record
documents:

  case<TAB>name<TAB>status=<status><TAB>reason=<reason><TAB>offset=<n><TAB>count=<n><TAB>words=<w1,w2,...>

`status` is `ok`, `invalid`, `limit`, or `aborted`; `count` is zero on a refusal,
as the pinned outcome's is; `words` is the emitted tape in document order, empty
on a refusal. `reason` is the model's own `LoadsError.reason`: `none` on
acceptance, the refusal constructor on a rejection, and `depthExceeded` on a
limit, where the pinned producer leaves the reason word unset. The comparator
compares the reason on rejections only and pins the limit pair separately.

The module imports `BodyOracle.Producer` so the consumer path is built with
H1's body-oracle producer in scope; the corpus is not asserted to satisfy its
hypothesis.
-/
import Zjson.ParserProof.BodyOracle.Producer
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.Stage1.Defs

namespace Zjson.ParserProof.Consumer

open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull

/-! ## Formatting -/

def hexChars : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

def hexDigit (n : Nat) : Char := hexChars.getD (n % 16) '0'

/-- Sixteen lowercase hex digits, zero padded. -/
def hex16 (v : Nat) : String :=
  String.ofList (List.map (fun i => hexDigit (v / 16 ^ (15 - i))) (List.range 16))

def joinComma : List String → String
  | [] => ""
  | [x] => x
  | x :: rest => x ++ "," ++ joinComma rest

def statusName : LoadsResult → String
  | .ok => "ok"
  | .invalid => "invalid"
  | .limit => "limit"
  | .aborted => "aborted"

def reasonName : LoadsReason → String
  | .none => "none"
  | .unexpectedEnd => "unexpectedEnd"
  | .unexpectedByte => "unexpectedByte"
  | .badLiteral => "badLiteral"
  | .badNumber => "badNumber"
  | .badEscape => "badEscape"
  | .unpairedSurrogate => "unpairedSurrogate"
  | .controlCharacter => "controlCharacter"
  | .expectedColon => "expectedColon"
  | .expectedComma => "expectedComma"
  | .trailingData => "trailingData"
  | .noncharacter => "noncharacter"
  | .depthExceeded => "depthExceeded"
  | .sinkAbort => "sinkAbort"

/-! ## The table -/

structure Case where
  name : String
  path : String
  cls : String

def parseCase (line : String) : Option Case :=
  match line.splitOn "\t" with
  | [name, path, cls] => some { name := name, path := path, cls := cls }
  | _ => none

def parseTable (text : String) : Option (List Case) :=
  let rows := (text.splitOn "\n").filter (fun l =>
    l ≠ "" ∧ ¬ l.startsWith "#" ∧ ¬ l.startsWith "name\t")
  List.mapM parseCase rows

/-! ## One run -/

def defaultDepthLimit : Nat := 128

def runCase (c : Case) : IO (Except String String) := do
  let bytes ← IO.FS.readBinFile c.path
  let doc : List Nat := bytes.toList.map (fun b => b.toNat)
  let n := doc.length
  let base : PhaseInput :=
    { n := n
      ep := Zjson.ParserProof.Stage1.entryArray doc n
      xp := []
      nxp := 0
      depthLimit := defaultDepthLimit }
  let s : PhaseState :=
    { doc := doc
      win := doc
      scratch := []
      tape := []
      count := 0
      capacity := n
      anyHi := doc.any (fun b => decide (0x80 ≤ b))
      error := none
      refusal := none }
  let cfg : WalkConfig :=
    { validateOnly := false, empty := false, policy := false, paddedBase := false,
      fastNum := false }
  let out := walkFull { cfg := cfg, base := base } s
  let err := out.state.error.getD ⟨.ok, .none, 0⟩
  let words := if out.res = .ok then out.state.tape else []
  let count := if out.res = .ok then out.state.tape.length else 0
  pure (.ok (s!"case\t{c.name}\tstatus={statusName out.res}\treason={reasonName err.reason}\toffset={err.offset}\tcount={count}\twords=" ++
    joinComma (words.map (fun w => hex16 w))))

def runMain : IO Unit := do
  let tablePath ← match ← IO.getEnv "CONSUMER_CASES" with
    | some p => pure p
    | none => pure "Zjson/ParserProof/Consumer/cases.tsv"
  let text ← IO.FS.readFile tablePath
  match parseTable text with
  | none =>
      IO.eprintln "error: cannot parse the consumer case table"
      IO.Process.exit 1
  | some cases =>
      for c in cases do
        match ← runCase c with
        | .error e =>
            IO.eprintln e
            IO.Process.exit 1
        | .ok line => IO.println line

end Zjson.ParserProof.Consumer

def main : IO Unit := Zjson.ParserProof.Consumer.runMain
