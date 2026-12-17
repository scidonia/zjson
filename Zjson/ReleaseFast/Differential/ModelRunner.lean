/-
The model side of the ReleaseFast semantic-fidelity differential.

The model does not re-stage the document. It consumes the staged input the
pinned C staging produced: `ep` (the real entry prefix plus the eight
sentinels), the escape list, `any_hi`, the document length and the requested
depth. The model input is

  ep  = captured[0 .. nep + 8) ++ replicate (n - nep) n

which is exactly `n + 8` slots, the same shape `Stage1.entryArray` produces.
As a separate observation the runner computes `Stage1.entryArray doc n` and
compares it with that padded capture; a difference reports the first index and
is a staging divergence.

One observation line per case, tab separated, in the grammar the record
documents:

  case<TAB>name<TAB>class=..<TAB>arm=..<TAB>status=..
  <TAB>reason=..<TAB>offset=..<TAB>count=..<TAB>words=<w1,...>
  <TAB>refusal=<TAPE_REJECT name|none>,<n><TAB>stage=<agree|diverge|absent>
  <TAB>stagefirst=<index|none><TAB>cfg=<validateOnly,empty,policy,paddedBase,fastNum>
  <TAB>pstatus=<ok|invalid|depthExceeded|outOfCapacity|unstaged>
  <TAB>preason=<public reason name><TAB>poffset=<n>

`status`, `reason`, `offset`, `words` and `refusal` are the raw walk's fields:
`status` is `ok`, `invalid`, `limit`, `aborted`, or `unstaged` for a document
the native staging refused (BOM, invalid UTF-8); `reason` is the model's own
`LoadsReason` constructor name. The walk is `walkFull` with `policyFold`
composed over its tape on the compiled policy arm, so an accepted body holding
a raw noncharacter records the pinned abort here. `words` is the model tape in
document order, empty on a refusal. `refusal` is the model's
`(refuse_reason, refuse_offset)` pair, named with the pinned `TAPE_REJECT_*`
vocabulary. `cfg` echoes the intended walk configuration for the observed arm.

`pstatus`, `preason` and `poffset` are the fold mirror of `Driver.c`'s
`fold_walk` over that raw result: the public pair the pinned fold produces.
`pstatus` is the public status name (or `unstaged`), `preason` the public
reason name, and `poffset` the public offset.
-/
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.Stage1.Defs
import Zjson.ReleaseFast.Differential.PolicyFold

namespace Zjson.ReleaseFast.Differential.ModelRunner

open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull
open Zjson.ReleaseFast.Policy

/-! ## Formatting -/

def hexChars : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

def hexDigit (v : Nat) : Char := hexChars.getD (v % 16) '0'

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

/-- The pinned `fold_walk`'s public pair over a model result: `(status, reason,
offset)`. The `aborted` branch exposes the refusal pair's public rendering; an
abort with no exposed refusal folds to `outOfCapacity/none` at the internal
offset, exactly as `fold_walk` does. -/
def publicPair (o : FullOut) : String × String × Nat :=
  match o.res with
  | .ok => ("ok", "none", 0)
  | .invalid =>
      match o.state.error with
      | some e => ("invalid", reasonName e.reason, e.offset)
      | none => ("invalid", "none", 0)
  | .limit =>
      match o.state.error with
      | some e =>
          (if e.reason = .depthExceeded then "depthExceeded" else "outOfCapacity",
           "none", e.offset)
      | none => ("outOfCapacity", "none", 0)
  | .aborted =>
      match adapterOut o with
      | some e => ("invalid", reasonName e.reason, e.offset)
      | none =>
          match o.state.error with
          | some e => ("outOfCapacity", "none", e.offset)
          | none => ("outOfCapacity", "none", 0)

/-- The pinned `TAPE_REJECT_*` name of a refusal reason word. -/
def tapeRejectName : Nat → String
  | 0 => "none"
  | 1 => "unexpectedEnd"
  | 2 => "unexpectedByte"
  | 3 => "badLiteral"
  | 4 => "badNumber"
  | 5 => "unterminatedString"
  | 6 => "badEscape"
  | 7 => "badUtf8"
  | 8 => "unpairedSurrogate"
  | 9 => "noncharacter"
  | 10 => "controlCharacter"
  | 11 => "expectedColon"
  | 12 => "expectedComma"
  | 13 => "expectedCloseBracket"
  | 14 => "expectedCloseBrace"
  | 15 => "trailingData"
  | 16 => "byteOrderMark"
  | _ => "unknown"

/-! ## Parsing helpers -/

def parseNat? (s : String) : Option Nat := s.toNat?

def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- One eight-digit lowercase hexadecimal word. -/
def parseHex8? (s : String) : Option Nat :=
  let cs := s.toList
  if cs.length ≠ 8 then none
  else cs.foldlM (fun v c => (hexVal? c).map (fun d => v * 16 + d)) 0

def parseHexList? (s : String) : Option (List Nat) :=
  if s = "" then some []
  else (s.splitOn ",").mapM parseHex8?

/-- The `key=value` fields of a dump or observation line, after the first two
tab-separated fields. -/
def fieldsOf (line : String) : List (String × String) :=
  (line.splitOn "\t").drop 2 |>.map (fun f =>
    match f.splitOn "=" with
    | [k, v] => (k, v)
    | k :: rest => (k, String.intercalate "=" rest)
    | [] => ("", ""))

def field? (fs : List (String × String)) (k : String) : Option String :=
  (fs.find? (fun p => p.1 == k)).map (fun p => p.2)

/-! ## The table -/

structure Case where
  name : String
  path : String
  cls : String
  depth : Nat
  bytes : Nat
  sha : String

def parseCase (line : String) : Option Case :=
  match line.splitOn "\t" with
  | [name, path, cls, depth, bytes, sha] => do
      let depth ← parseNat? depth
      let bytes ← parseNat? bytes
      pure { name, path, cls, depth, bytes, sha }
  | _ => none

def parseTable (text : String) : Option (List Case) :=
  let rows := (text.splitOn "\n").filter (fun l =>
    l ≠ "" ∧ ¬ l.startsWith "#" ∧ ¬ l.startsWith "name\t")
  rows.mapM parseCase

/-! ## The stage dump -/

structure Dump where
  name : String
  n : Nat
  nep : Nat
  anyhi : Nat
  hasxp : Nat
  nxp : Nat
  arm : String
  ep : List Nat
  xp : List Nat

def parseDump (line : String) : Option Dump := do
  match line.splitOn "\t" with
  | first :: name :: _ =>
      if first ≠ "case" then failure
      let fs := fieldsOf line
      let n ← field? fs "n" >>= parseNat?
      let nep ← field? fs "nep" >>= parseNat?
      let anyhi ← field? fs "anyhi" >>= parseNat?
      let hasxp ← field? fs "hasxp" >>= parseNat?
      let nxp ← field? fs "nxp" >>= parseNat?
      let arm ← field? fs "arm"
      let ep ← field? fs "ep" >>= parseHexList?
      let xp ← field? fs "xp" >>= parseHexList?
      pure { name, n, nep, anyhi, hasxp, nxp, arm, ep, xp }
  | _ => none

def parseDumps (text : String) : Option (List Dump) :=
  let rows := (text.splitOn "\n").filter (fun l => l ≠ "")
  rows.mapM parseDump

/-! ## Staged-input comparison and the walk -/

def firstDiff : List Nat → List Nat → Option (Nat × Nat × Nat)
  | [], [] => none
  | x :: xs, y :: ys =>
      if x = y then
        match firstDiff xs ys with
        | none => none
        | some (i, a, b) => some (i + 1, a, b)
      else some (0, x, y)
  | _, _ => none

def cfgOfArm : String → WalkConfig
  | "empty" =>
      { validateOnly := true, empty := true, policy := false, paddedBase := true,
        fastNum := true }
  | _ =>
      { validateOnly := true, empty := false, policy := true, paddedBase := true,
        fastNum := true }

def cfgLine : String → String
  | "empty" => "1,1,0,1,1"
  | "nopol" => "1,0,1,1,1"
  | "pol" => "1,0,1,1,1"
  | _ => "-"

def depthClamp (requested : Nat) : Nat := if requested < 520 then requested else 520

def runCase (c : Case) (dump? : Option Dump) : IO (Except String String) := do
  let bytes ← IO.FS.readBinFile c.path
  let doc : List Nat := bytes.toList.map (fun b => b.toNat)
  let n := doc.length
  if n ≠ c.bytes then
    return .error s!"model: document length changed case={c.name}"
  match dump? with
  | none =>
      if c.cls ≠ "stage" then
        return .error s!"model: case {c.name} has no stage dump"
      pure (.ok s!"case\t{c.name}\tclass={c.cls}\tarm=none\tstatus=unstaged\treason=none\toffset=0\tcount=0\twords=\trefusal=none,0\tstage=absent\tstagefirst=none\tcfg=-\tpstatus=unstaged\tpreason=none\tpoffset=0")
  | some d =>
      if c.cls = "stage" then
        return .error s!"model: case {c.name} is marked stage but was staged"
      if d.n ≠ n then
        return .error s!"model: dump length {d.n} differs from {n} case={c.name}"
      if d.ep.length ≠ d.nep + 8 then
        return .error s!"model: captured entry stream is {d.ep.length}, want {d.nep + 8} case={c.name}"
      if d.xp.length ≠ d.nxp then
        return .error s!"model: captured escape list is {d.xp.length}, want {d.nxp} case={c.name}"
      if d.nep > n then
        return .error s!"model: captured entry count {d.nep} exceeds n case={c.name}"
      let padded := d.ep ++ List.replicate (n - d.nep) n
      if padded.length ≠ n + 8 then
        return .error s!"model: padded staged input is {padded.length}, want {n + 8} case={c.name}"
      let expected := Zjson.ParserProof.Stage1.entryArray doc n
      let diff := firstDiff expected padded
      match diff with
      | some (i, a, b) =>
          IO.eprintln s!"stage-diverge case={c.name} index={i} model={a} native={b}"
      | none => pure ()
      let stage := match diff with | none => "agree" | some _ => "diverge"
      let stagefirst :=
        match diff with | none => "none" | some (i, _, _) => toString i
      let base : PhaseInput :=
        { n := n
          ep := padded
          xp := d.xp
          nxp := d.nxp
          depthLimit := depthClamp c.depth }
      let s : PhaseState :=
        { doc := doc
          win := doc
          scratch := []
          tape := []
          count := 0
          capacity := if n = 0 then 1 else n
          anyHi := d.anyhi != 0
          error := none
          refusal := none }
      let cfg := cfgOfArm d.arm
      let out := policyFold cfg (walkFull { cfg := cfg, base := base } s)
      let err := out.state.error.getD ⟨.ok, .none, 0⟩
      let words := if out.res = .ok then out.state.tape else []
      let count := if out.res = .ok then out.state.tape.length else 0
      let refusal :=
        match out.state.refusal with
        | some r => s!"{tapeRejectName r.reason},{r.offset}"
        | none => "none,0"
      let (pstatus, preason, poffset) := publicPair out
      pure (.ok (s!"case\t{c.name}\tclass={c.cls}\tarm={d.arm}\tstatus={statusName out.res}\treason={reasonName err.reason}\toffset={err.offset}\tcount={count}\twords=" ++
        joinComma (words.map hex16) ++
        s!"\trefusal={refusal}\tstage={stage}\tstagefirst={stagefirst}\tcfg={cfgLine d.arm}\tpstatus={pstatus}\tpreason={preason}\tpoffset={poffset}"))

def runMain : IO Unit := do
  let tablePath ← match ← IO.getEnv "R6_CASES" with
    | some p => pure p
    | none => pure "Zjson/ReleaseFast/Differential/cases.tsv"
  let stagePath ← match ← IO.getEnv "R6_STAGE" with
    | some p => pure p
    | none =>
        IO.eprintln "model: R6_STAGE is required"
        IO.Process.exit 1
  let tableText ← IO.FS.readFile tablePath
  let stageText ← IO.FS.readFile stagePath
  match parseTable tableText, parseDumps stageText with
  | none, _ =>
      IO.eprintln "model: cannot parse the differential case table"
      IO.Process.exit 1
  | _, none =>
      IO.eprintln "model: cannot parse the stage dump"
      IO.Process.exit 1
  | some cases, some dumps =>
      for c in cases do
        match ← runCase c (dumps.find? (fun d => d.name == c.name)) with
        | .error e =>
            IO.eprintln e
            IO.Process.exit 1
        | .ok line => IO.println line

end Zjson.ReleaseFast.Differential.ModelRunner

def main : IO Unit := Zjson.ReleaseFast.Differential.ModelRunner.runMain
