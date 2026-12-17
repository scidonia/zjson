/-
Lexical census of the measured JSON fragment.

`rowsIn` lexes a source through the lexer under test and classifies the token
stream into the fragment spec's rows. Single-token rows match by token kind or
builtin name; the pointer/slice rows match by byte-span adjacency, so
whitespace cannot manufacture a row and the classifier measures the corpus
rather than trusting fixture tags.

`specAdmitted` is the 31-row present set in spec order; `specAbsent` is the
16-row absent set.
-/

import Zjson.Surface.Span
import Zjson.JsonSurface.Syntax.Error
import Zjson.JsonSurface.Syntax.Token
import Zjson.JsonSurface.Syntax.Lexer

namespace Zjson.JsonSurface.Syntax

namespace Census

/-- The 31 census rows whose count is nonzero in the pinned kernel, in spec
order (`json-surface/spec/zig-surface-json.md:104-134`). -/
def specAdmitted : Array String := #[
  "fn", "pub", "const", "var", "struct", "extern", "callconv", "comptime",
  "inline", "if", "else", "while", "return", "and", "or",
  "@export", "@import", "@intCast", "@truncate", "@bitCast", "@ptrCast",
  "@sizeOf", "@offsetOf", "@as", "@splat", "@Vector", "@ctz", "@compileError",
  "[*]", "*const", "*align"
]

/-- The 16 census rows whose count is zero in the pinned kernel, in spec order
(`json-surface/spec/zig-surface-json.md:144-159`). -/
def specAbsent : Array String := #[
  "enum", "union", "export", "noalias", "for", "break", "continue", "try",
  "switch", "catch", "orelse", "defer", "errdefer", "@alignCast", "?*", "?["
]

/-- Whether an identifier spells one of the census-absent keyword rows. The
lexer keeps these words as identifiers so the parser can reject them with
their own codes; the census still measures the row. -/
def absentWordRow (n : String) : Bool :=
  n == "enum" || n == "union" || n == "export" || n == "noalias" ||
    n == "for" || n == "break" || n == "continue" || n == "try" ||
    n == "switch" || n == "catch" || n == "orelse" || n == "defer" ||
    n == "errdefer"

/-- The census row a single token spells, if any. -/
def tokenRow : Tok → Option String
  | ⟨kind, _⟩ =>
    match kind with
    | .kwFn => some "fn"
    | .kwPub => some "pub"
    | .kwConst => some "const"
    | .kwVar => some "var"
    | .kwStruct => some "struct"
    | .kwExtern => some "extern"
    | .kwCallconv => some "callconv"
    | .kwComptime => some "comptime"
    | .kwInline => some "inline"
    | .kwIf => some "if"
    | .kwElse => some "else"
    | .kwWhile => some "while"
    | .kwReturn => some "return"
    | .kwAnd => some "and"
    | .kwOr => some "or"
    | .ident n => if absentWordRow n then some n else none
    | .builtin n => some ("@" ++ n)
    | _ => none

/-- The census row two adjacent tokens spell, if any. Adjacency is byte
adjacency: the first token must stop exactly where the second starts. -/
def adjacentRow (a b : Tok) : Option String :=
  if a.kind == .star && b.kind == .kwConst && a.span.stop == b.span.start then
    some "*const"
  else if a.kind == .star && b.kind == .kwAlign && a.span.stop == b.span.start then
    some "*align"
  else if a.kind == .question && b.kind == .star && a.span.stop == b.span.start then
    some "?*"
  else if a.kind == .question && b.kind == .lbracket && a.span.stop == b.span.start then
    some "?["
  else none

/-- The census row three adjacent tokens spell (`[*]`), if any. -/
def adjacentRow3 (a b c : Tok) : Option String :=
  if a.kind == .lbracket && b.kind == .star && c.kind == .rbracket &&
      a.span.stop == b.span.start && b.span.stop == c.span.start then
    some "[*]"
  else none

/-- Walk the token stream once, collecting every row occurrence. -/
partial def collectRows (toks : Array Tok) (i : Nat) (acc : Array String) : Array String :=
  match toks[i]? with
  | none => acc
  | some t =>
    let acc := match tokenRow t with
      | some r => acc.push r
      | none => acc
    let acc := match toks[i + 1]? with
      | some b => match adjacentRow t b with
        | some r => acc.push r
        | none => acc
      | none => acc
    let acc := match toks[i + 1]?, toks[i + 2]? with
      | some b, some c => match adjacentRow3 t b c with
        | some r => acc.push r
        | none => acc
      | _, _ => acc
    collectRows toks (i + 1) acc

/-- The row occurrences in a token stream, in source order. -/
def rowsOfTokens (toks : Array Tok) : Array String := collectRows toks 0 #[]

/-- Lex a source and classify its rows. -/
def rowsIn (src : String) : Except SyntaxError (Array String) := do
  let toks ← Lexer.lex src
  pure (rowsOfTokens toks)

/-- Row occurrences of a source, ignoring a lexical rejection. Used for reject
fixtures whose source deliberately exercises a lexical rejection. -/
def rowsInLenient (src : String) : Array String :=
  match Lexer.lex src with
  | .ok toks => rowsOfTokens toks
  | .error _ => #[]

/-- Row occurrences over a corpus, failing if any source fails to lex. -/
def rowsOfCorpus (corpus : Array (String × String)) :
    Except SyntaxError (Array String) := do
  let mut acc : Array String := #[]
  for (_, src) in corpus do
    let rs ← rowsIn src
    acc := acc ++ rs
  pure acc

/-- Row occurrences over a corpus, skipping sources that fail to lex. -/
def rowsOfCorpusLenient (corpus : Array (String × String)) : Array String :=
  corpus.foldl (fun acc p => acc ++ rowsInLenient p.2) #[]

/-- Sort and remove duplicates, so a row set can be compared with the spec. -/
def dedupSorted (xs : Array String) : Array String :=
  let sorted := xs.qsort (fun a b => a < b)
  let step := fun (p : Array String × Option String) (x : String) =>
    match p.2 with
    | some y => if y == x then p else (p.1.push x, some x)
    | none => (p.1.push x, some x)
  (sorted.foldl step (#[], none)).1

/-- The distinct rows a corpus contains, sorted. -/
def rowSet (corpus : Array (String × String)) : Except SyntaxError (Array String) := do
  pure (dedupSorted (← rowsOfCorpus corpus))

/-- The distinct rows a lenient corpus contains, sorted. -/
def rowSetLenient (corpus : Array (String × String)) : Array String :=
  dedupSorted (rowsOfCorpusLenient corpus)

end Census

end Zjson.JsonSurface.Syntax
