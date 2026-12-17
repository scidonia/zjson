/-
Coverage classification of a Zig corpus against the measured JSON fragment.

The recognizer is closed by construction. A source's census rows come from the
L2 lexer and the L2 census helpers (`tokenRow`, `adjacentRow`, `adjacentRow3`),
so the counted vocabulary is exactly the 47 rows `json-surface/scan.sh`
measures. The L2 parser decides admission: an item either parses fully, stops
at one of the 16 census-absent forms (`ForbiddenForm`, a deliberate refusal
with a stable code), or fails for another `ErrorKind`, which is an `uncovered`
construct named by that rejection.

Top-level items are split at their own boundaries and parsed independently;
within one item `parse` is first-error, so a designated form still stops that
item before any later construct. A designated item is a deliberate refusal and
not a failure. Census rows are still counted across the whole source.

Every rejection is one of the closed `ErrorKind` constructors, so no
construct name is invented here.
-/

import Zjson.JsonSurface.Syntax.Parser
import Zjson.JsonSurface.Syntax.Lexer
import Zjson.JsonSurface.Syntax.Census
import Zjson.JsonSurface.Syntax.Error
import Zjson.JsonSurface.Syntax.Token
import Zjson.JsonSurface.Syntax.Ast

namespace Zjson.JsonSurface.Coverage

open Zjson.JsonSurface.Syntax

open Zjson.Surface (Span)

/-- The coverage verdict for a census row or for one occurrence. -/
inductive Status where
  /-- A present row whose every containing file parsed fully or stopped at a
  designated rejection. -/
  | admitted
  /-- A present row with no occurrence in the scanned corpus. -/
  | unused
  /-- A present row occurring in a file that failed for a non-forbidden or
  lexical reason. -/
  | unresolved
  /-- A census-absent row: a deliberate refusal, not a coverage failure. -/
  | designated (form code : String)
  /-- A rejection whose code is not one of the designated codes. -/
  | uncovered (name : String)
  deriving Repr, BEq, DecidableEq

/-- One classified occurrence. `row` is a census row, or the construct name
for an uncovered rejection. -/
structure Occurrence where
  row : String
  line : Nat
  kind : Status
  deriving Repr, BEq, DecidableEq

/-- Everything one source contributes to the run. -/
structure SourceReport where
  /-- The path text printed in anchors. -/
  path : String
  /-- Census-row occurrences in source order, classified per item. -/
  occurrences : Array Occurrence
  /-- One occurrence per item rejected for a non-designated reason. -/
  uncovered : Array Occurrence
  deriving Repr, BEq, DecidableEq

/-- The 47 census rows in `json-surface/scan.sh` BEGIN order. -/
def scanRowOrder : Array String := #[
  "fn", "pub", "const", "var",
  "struct", "enum", "union",
  "extern", "export", "callconv",
  "comptime", "inline", "noalias",
  "if", "else", "while", "for",
  "break", "continue", "return", "try",
  "switch", "catch", "orelse",
  "defer", "errdefer", "and", "or",
  "@export", "@import", "@intCast",
  "@truncate", "@bitCast", "@ptrCast",
  "@alignCast", "@sizeOf", "@offsetOf",
  "@as", "@splat", "@Vector", "@ctz",
  "@compileError",
  "[*]", "*const", "*align", "?*", "?["
]

/-- The stable code of a census-absent row. `?T` is not a census row, so it
has no code here. -/
def codeOfRow (r : String) : Option String :=
  match r with
  | "enum" => some "E_ENUM"
  | "union" => some "E_UNION"
  | "export" => some "E_EXPORT"
  | "noalias" => some "E_NOALIAS"
  | "for" => some "E_FOR"
  | "break" => some "E_BREAK"
  | "continue" => some "E_CONTINUE"
  | "try" => some "E_TRY"
  | "switch" => some "E_SWITCH"
  | "catch" => some "E_CATCH"
  | "orelse" => some "E_ORELSE"
  | "defer" => some "E_DEFER"
  | "errdefer" => some "E_ERRDEFER"
  | "@alignCast" => some "E_ALIGNCAST"
  | "?*" => some "E_OPT_PTR"
  | "?[" => some "E_OPT_SLICE"
  | _ => none

/-- The 1-based line containing byte position `bytePos`: one plus the newlines
strictly before it. The source is measured in its UTF-8 bytes, so this is
correct for non-ASCII text. -/
def lineOf (src : String) (bytePos : Nat) : Nat :=
  Id.run do
    let bs := src.toUTF8
    let stop := min bytePos bs.size
    let mut line := 1
    let mut i := 0
    while i < stop do
      if bs.get! i == (10 : UInt8) then
        line := line + 1
      i := i + 1
    return line

/-- The source text between two byte positions. -/
def byteSlice (src : String) (start stop : Nat) : String :=
  let bs := src.toUTF8
  let s := min start bs.size
  let e := min stop bs.size
  if e ≤ s then "" else String.fromUTF8! (bs.extract s e)

/-- Row occurrences with their byte position, walking the token stream the way
`Census.collectRows` does: the token row, then the two-token and three-token
adjacency rows anchored at the same token. -/
partial def collectHits (toks : Array Tok) (i : Nat)
    (acc : Array (String × Nat)) : Array (String × Nat) :=
  match toks[i]? with
  | none => acc
  | some t =>
    let acc := match Census.tokenRow t with
      | some r => acc.push (r, t.span.start)
      | none => acc
    let acc := match toks[i + 1]? with
      | some b => match Census.adjacentRow t b with
        | some r => acc.push (r, t.span.start)
        | none => acc
      | none => acc
    let acc := match toks[i + 1]?, toks[i + 2]? with
      | some b, some c => match Census.adjacentRow3 t b c with
        | some r => acc.push (r, t.span.start)
        | none => acc
      | _, _ => acc
    collectHits toks (i + 1) acc

/-- The census-row occurrences of a token stream, with byte positions, in
source order. Rows outside the 47-row set (an unmeasured builtin, say) are not
occurrences of a census row and are dropped. -/
def rowOccurrences (toks : Array Tok) : Array (String × Nat) :=
  (collectHits toks 0 #[]).filter (fun h => scanRowOrder.contains h.1)

/-- Split a token stream into top-level item spans. Depth is tracked over
`{}`, `()`, `[]` (each opening `+1`, each closing `-1`, clamped at zero); an
item ends at a `.semi` that leaves depth zero, or at a `.rbrace` that leaves
depth zero when the next token is not a `.semi`. The final item ends at the
last token's `span.stop`. An item starts at its first token's `span.start`, so
comments between items fall outside every span while comments inside an item
stay in its slice. -/
def splitItems (toks : Array Tok) : Array Span :=
  Id.run do
    let mut items : Array Span := #[]
    let mut depth : Nat := 0
    let mut start : Nat := 0
    let mut started : Bool := false
    let mut i := 0
    while i < toks.size do
      let some t := toks[i]? | pure ()
      unless started do
        start := t.span.start
        started := true
      match t.kind with
      | .lparen | .lbracket | .lbrace => depth := depth + 1
      | .rparen | .rbracket | .rbrace => depth := depth - 1
      | _ => pure ()
      let ends : Bool :=
        if depth == 0 then
          t.kind == .semi ||
            (t.kind == .rbrace &&
              match toks[i + 1]? with
              | some n => n.kind != .semi
              | none => true)
        else false
      if ends then
        items := items.push (Span.of start t.span.stop)
        started := false
      i := i + 1
    if started then
      match toks[toks.size - 1]? with
      | some last => items := items.push (Span.of start last.span.stop)
      | none => pure ()
    return items

/-- The name an uncovered rejection is reported under. The payload of a
non-forbidden `ErrorKind` names the construct; `unsupportedForm "top-level
declaration"` is a position description rather than a construct name, so that
one is named by the source slice at the error span. -/
def uncoveredName (src : String) (e : SyntaxError) : String :=
  match e.kind with
  | .forbidden form => form.describe
  | .unexpectedToken _ found => found
  | .unexpectedEnd _ => "end of input"
  | .unsupportedOperator op => op
  | .unsupportedLiteral cls => cls
  | .unsupportedBuiltin name => name
  | .unsupportedType what => what
  | .unsupportedForm what =>
      if what == "top-level declaration" then
        let sl := byteSlice src e.span.start e.span.stop
        if sl.isEmpty then what else sl
      else what
  | .invalidAssignmentTarget found => found
  | .chainedComparison op => op

/-- Classify one occurrence, whose byte position becomes a line, given whether
its item admitted the surrounding input (parsed fully or stopped at a
designated rejection). -/
def classifyHit (src : String) (admitted : Bool) (h : String × Nat) : Occurrence :=
  let line := lineOf src h.2
  match codeOfRow h.1 with
  | some code => ⟨h.1, line, .designated h.1 code⟩
  | none => ⟨h.1, line, if admitted then .admitted else .unresolved⟩

/-- Classify a source against the closed recognizer. Top-level items are parsed
independently, so a rejection in one item does not hide the next item. `display`
is the path text printed in anchors; `src` is the source itself. -/
def classifySource (display src : String) : SourceReport :=
  Id.run do
    match Lexer.lex src with
    | .error e =>
        let name := uncoveredName src e
        return { path := display
                 occurrences := #[]
                 uncovered := #[⟨name, lineOf src e.span.start, .uncovered name⟩] }
    | .ok toks =>
        let hits := rowOccurrences toks
        let mut occurrences : Array Occurrence := #[]
        let mut uncovered : Array Occurrence := #[]
        for span in splitItems toks do
          let itemSrc := byteSlice src span.start span.stop
          let inSpan := hits.filter (fun h => span.start ≤ h.2 && h.2 < span.stop)
          match parse itemSrc with
          | .ok _ =>
              occurrences := occurrences ++ inSpan.map (classifyHit src true)
          | .error e =>
              match e.kind with
              | .forbidden _ =>
                  occurrences := occurrences ++ inSpan.map (classifyHit src true)
              | _ =>
                  let name := uncoveredName itemSrc e
                  occurrences := occurrences ++ inSpan.map (classifyHit src false)
                  uncovered := uncovered.push
                    ⟨name, lineOf src (span.start + e.span.start), .uncovered name⟩
        return { path := display, occurrences := occurrences, uncovered := uncovered }

/-- The uncovered rejections of a report, as occurrences. -/
def SourceReport.uncoveredList (r : SourceReport) : Array Occurrence :=
  (r.occurrences.filter (fun o =>
    match o.kind with
    | .uncovered _ => true
    | _ => false)) ++ r.uncovered

end Zjson.JsonSurface.Coverage
