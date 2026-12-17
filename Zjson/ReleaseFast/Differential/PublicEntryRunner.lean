/-
# The public-entry differential runner

For every row of `public-cases.tsv` this executable reads the row's source
document (path, byte length and sha256 looked up in the untouched `cases.tsv`),
constructs the row's `Limits`, and evaluates both entries at those limits:

* `LeanLLVM.JSON.parseBytes` — the reference parser, over the same bytes;
* `LeanLLVM.JSON.parseBytesNativeTape` — the public native entry, which calls
  the linked `leanllvm_json_tape_native` adapter.

One tab-separated observation row is printed per case.  On success the row
carries the reference token list, its independently packed words
(`packedTokens`), the buffer's own words read back with `readWord`, the token
list decoded from those words with `recordToken`, the record count and the
buffer extent.  On a refusal it carries the exact `ParseError` in a canonical
text form.  A row whose two entries do not agree, whose reference outcome is not
the table's declared outcome, or whose success extent/decode round trip fails is
a divergence: the executable prints the first differing field to stderr and
exits nonzero.

The runner writes nothing but the observation stream; `public-run.sh` verifies
the corpus hashes, runs the producer control, and only then lets
`public-compare.sh` gate the stream.  `checks/verify-public.sh` reproduces the
record and compares it byte for byte.
-/
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.Parse
import Zjson.ParserProof.Agreement.Defs

set_option autoImplicit false

namespace Zjson.ReleaseFast.Differential.PublicEntryRunner

open LeanLLVM
open LeanLLVM.JSON

/-! ## Tables -/

structure SourceCase where
  name : String
  path : String
  cls : String
  depth : Nat
  bytes : Nat
  sha : String
deriving Repr

structure PublicRow where
  name : String
  source : String
  coverage : String
  outcome : String
  maxInput : Nat
  maxDepth : Nat
  maxTokens : Nat
deriving Repr

def parseNatField (s : String) : Option Nat := s.toNat?

def parseSource (line : String) : Option SourceCase :=
  match line.splitOn "\t" with
  | [name, path, cls, depth, bytes, sha] => do
      let depth ← parseNatField depth
      let bytes ← parseNatField bytes
      pure { name, path, cls, depth, bytes, sha }
  | _ => none

def parsePublic (line : String) : Option PublicRow :=
  match line.splitOn "\t" with
  | [name, source, coverage, outcome, mi, md, mt] => do
      let maxInput ← parseNatField mi
      let maxDepth ← parseNatField md
      let maxTokens ← parseNatField mt
      pure { name, source, coverage, outcome, maxInput, maxDepth, maxTokens }
  | _ => none

/-- The data rows of a tab-separated table: no blank lines, no `#` comments and
no `name` header. -/
def dataLines (text : String) : List String :=
  (text.splitOn "\n").filter (fun l =>
    l ≠ "" && !l.startsWith "#" && !l.startsWith "name\t")

def tableRows {α : Type} (text : String) (p : String → Option α) : Option (List α) :=
  (dataLines text).mapM p

/-! ## Rendering -/

def hexDigit (v : Nat) : Char :=
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + (v - 10))

/-- `digits` lowercase hexadecimal digits, zero padded. -/
def hexN (digits v : Nat) : String :=
  String.ofList ((List.range digits).map (fun i =>
    hexDigit ((v / 16 ^ (digits - 1 - i)) % 16)))

def hex16 (v : UInt64) : String := hexN 16 v.toNat

def hexByte (b : UInt8) : String := hexN 2 b.toNat

def hexBytes (bs : ByteArray) : String :=
  if bs.size = 0 then "-" else String.intercalate "" (bs.toList.map hexByte)

def punctName : Punct → String
  | .openBracket => "openBracket"
  | .closeBracket => "closeBracket"
  | .openBrace => "openBrace"
  | .closeBrace => "closeBrace"
  | .comma => "comma"
  | .colon => "colon"

def tokenText : Token → String
  | .punct k s =>
      "punct." ++ punctName k ++ ":" ++ toString s.start ++ ":" ++ toString s.stop
  | .null s => "null:" ++ toString s.start ++ ":" ++ toString s.stop
  | .bool b s =>
      (if b then "bool.true:" else "bool.false:") ++
        toString s.start ++ ":" ++ toString s.stop
  | .number s => "number:" ++ toString s.start ++ ":" ++ toString s.stop
  | .string s => "string:" ++ toString s.start ++ ":" ++ toString s.stop

def tokensText (ts : List Token) : String :=
  String.intercalate "," (ts.map tokenText)

def wordsText (ws : List Nat) : String :=
  String.intercalate "," (ws.map (hexN 16))

def rejectText : Reject → String
  | .unexpectedEnd p => "unexpectedEnd:" ++ toString p
  | .unexpectedByte p b => "unexpectedByte:" ++ toString p ++ ":" ++ toString b.toNat
  | .badLiteral p lit => "badLiteral:" ++ toString p ++ ":" ++ hexBytes lit
  | .badNumber p => "badNumber:" ++ toString p
  | .unterminatedString p => "unterminatedString:" ++ toString p
  | .badEscape p => "badEscape:" ++ toString p
  | .badUTF8 p => "badUTF8:" ++ toString p
  | .unpairedSurrogate p => "unpairedSurrogate:" ++ toString p
  | .noncharacter p => "noncharacter:" ++ toString p
  | .controlCharacter p => "controlCharacter:" ++ toString p
  | .expectedColon p => "expectedColon:" ++ toString p
  | .expectedComma p => "expectedComma:" ++ toString p
  | .expectedCloseBracket p => "expectedCloseBracket:" ++ toString p
  | .expectedCloseBrace p => "expectedCloseBrace:" ++ toString p
  | .trailingData p => "trailingData:" ++ toString p
  | .byteOrderMark => "byteOrderMark"

def errorText : ParseError → String
  | .invalid r => "invalid:" ++ rejectText r
  | .inputTooLong => "inputTooLong"
  | .depthExceeded => "depthExceeded"
  | .outOfCapacity => "outOfCapacity"

def errorStatus : ParseError → String
  | .invalid _ => "invalid"
  | .inputTooLong => "inputTooLong"
  | .depthExceeded => "depthExceeded"
  | .outOfCapacity => "outOfCapacity"

/-! ## The two observations -/

/-- One entry's observation of one input at one limit set.  `size` is the packed
extent on success and `0` on a refusal. -/
structure Obs where
  status : String
  error : String
  count : Nat
  tokens : List Token
  words : List Nat
  size : Nat
  inputOk : Bool

def refObs (l : Limits) (doc : ByteArray) : Obs :=
  match parseBytes l doc with
  | .ok t =>
      { status := "ok"
        error := "none"
        count := t.tokens.length
        tokens := t.tokens
        words := Zjson.ParserProof.Agreement.packedTokens t.tokens
        size := 16 + 8 * t.tokens.length
        inputOk := t.input == doc }
  | .error e =>
      { status := errorStatus e
        error := errorText e
        count := 0
        tokens := []
        words := []
        size := 0
        inputOk := true }

/-- The public entry's observation.  The buffer words are read with `readWord`
and decoded with `recordToken`, independently of the reference token list. -/
def natObs (l : Limits) (doc : ByteArray) : Obs :=
  match parseBytesNativeTape l doc with
  | .ok t =>
      let words := (List.range t.count).map
        (fun i => (readWord t.buffer (recordOffset i)).toNat)
      let tokens := (List.range t.count).map
        (fun i => recordToken (readWord t.buffer (recordOffset i)))
      { status := "ok"
        error := "none"
        count := t.count
        tokens := tokens
        words := words
        size := t.buffer.size
        inputOk := t.input == doc }
  | .error e =>
      { status := errorStatus e
        error := errorText e
        count := 0
        tokens := []
        words := []
        size := 0
        inputOk := true }

/-- The first field at which the two observations, the declared outcome or the
success extent/decode invariant fails, in a fixed order. -/
def firstDiff (r n : Obs) (declared : String) : Option String :=
  if r.status ≠ declared then some "outcome"
  else if n.inputOk = false then some "nat.input"
  else if r.status ≠ n.status then some "nat.status"
  else if r.error ≠ n.error then some "nat.error"
  else if r.count ≠ n.count then some "nat.count"
  else if r.tokens ≠ n.tokens then some "nat.tokens"
  else if r.words ≠ n.words then some "nat.words"
  else if r.status = "ok" && n.size ≠ 16 + 8 * n.count then some "nat.size"
  else if r.status = "ok" && r.size ≠ 16 + 8 * r.count then some "ref.size"
  else if r.status = "ok" && r.count ≠ r.tokens.length then some "ref.count"
  else if r.status = "ok" && n.count ≠ n.tokens.length then some "nat.count"
  else none

/-! ## The row -/

def limitsText (p : PublicRow) : String :=
  toString p.maxInput ++ "," ++ toString p.maxDepth ++ "," ++
    toString p.maxTokens

def rowText (p : PublicRow) (c : SourceCase) (r n : Obs)
    (fd : Option String) : String :=
  let klass := if fd.isNone then "agree" else "diverge"
  let diff := fd.getD "none"
  String.intercalate "\t"
    [ "case", p.name
    , "source=" ++ p.source
    , "coverage=" ++ p.coverage
    , "outcome=" ++ p.outcome
    , "limits=" ++ limitsText p
    , "bytes=" ++ toString c.bytes
    , "sha=" ++ c.sha
    , "ref.status=" ++ r.status
    , "ref.error=" ++ r.error
    , "ref.count=" ++ toString r.count
    , "ref.size=" ++ toString r.size
    , "ref.tokens=" ++ tokensText r.tokens
    , "ref.words=" ++ wordsText r.words
    , "nat.status=" ++ n.status
    , "nat.error=" ++ n.error
    , "nat.count=" ++ toString n.count
    , "nat.size=" ++ toString n.size
    , "nat.tokens=" ++ tokensText n.tokens
    , "nat.words=" ++ wordsText n.words
    , "class=" ++ klass
    , "first_diff=" ++ diff ]

def runMain : IO Unit := do
  let tablePath := (← IO.getEnv "PUBLIC_TABLE").getD
    "Zjson/ReleaseFast/Differential/public-cases.tsv"
  let casesPath := (← IO.getEnv "PUBLIC_CASES").getD
    "Zjson/ReleaseFast/Differential/cases.tsv"
  let tableText ← IO.FS.readFile tablePath
  let casesText ← IO.FS.readFile casesPath
  let rows ← match tableRows tableText parsePublic with
    | some rs => pure rs
    | none =>
        IO.eprintln "public-entry: cannot parse the public case table"
        IO.Process.exit 1
  let sources ← match tableRows casesText parseSource with
    | some cs => pure cs
    | none =>
        IO.eprintln "public-entry: cannot parse the source case table"
        IO.Process.exit 1
  let mut diverged : Nat := 0
  let mut first : Option String := none
  for p in rows do
    let c ← match sources.find? (fun c => c.name == p.source) with
      | some c => pure c
      | none =>
          IO.eprintln s!"public-entry: unknown source case {p.source} for {p.name}"
          IO.Process.exit 1
    let doc ← IO.FS.readBinFile c.path
    if doc.size ≠ c.bytes then
      IO.eprintln s!"public-entry: fixture length {doc.size} differs from {c.bytes} for {c.path}"
      IO.Process.exit 1
    let l : Limits :=
      { maxInput := p.maxInput, maxDepth := p.maxDepth, maxTokens := p.maxTokens }
    let r := refObs l doc
    let n := natObs l doc
    let fd := firstDiff r n p.outcome
    IO.println (rowText p c r n fd)
    match fd with
    | some f =>
        diverged := diverged + 1
        if first.isNone then
          first := some s!"case={p.name} field={f}"
    | none => pure ()
  if diverged > 0 then
    IO.eprintln s!"public-entry: {diverged} divergent row(s); first {first.getD "?"}"
    IO.Process.exit 1

end Zjson.ReleaseFast.Differential.PublicEntryRunner

def main : IO Unit := Zjson.ReleaseFast.Differential.PublicEntryRunner.runMain
