/-
Contract driver for the JSON fragment parser.

Runs `parse` over the admitted, reject and syntax-reject corpora and prints one
line per fixture, in corpus order, then the census line. A fixture that does
not behave as its corpus expects produces a failure line, and the process
exits nonzero after the whole report has been printed.

The report is the observable output of this process: no file, network, clock
or randomness is read.
-/

import Zjson.JsonSurface.Syntax.Parser
import Zjson.JsonSurface.Syntax.Fixtures
import Zjson.JsonSurface.Syntax.Census
import Zjson.JsonSurface.Syntax.Error
import Zjson.JsonSurface.Syntax.Ast

namespace Zjson.JsonSurface.Syntax.Contracts

open Zjson.JsonSurface.Syntax

/-- The `Item` constructor name, as the report prints it. -/
def itemKind : Item → String
  | .constDecl .. => "constDecl"
  | .varDecl .. => "varDecl"
  | .fnItem .. => "fnItem"
  | .comptimeBlock .. => "comptimeBlock"
  | .errorSetDecl .. => "errorSetDecl"

/-- One report line for an admitted fixture. -/
def admitLine (name src : String) : IO Bool := do
  match parse src with
  | .ok m =>
      let first := match m.items[0]? with
        | some it => itemKind it
        | none => "none"
      IO.println s!"admit {name} items={m.items.size} first={first}"
      pure true
  | .error e =>
      IO.println s!"admit {name} ERROR {e.code} [{e.span.start},{e.span.stop})"
      pure false

/-- One report line for a reject fixture. -/
def rejectLine (name src : String) : IO Bool := do
  match parse src with
  | .error e =>
      IO.println s!"reject {name} {e.code} [{e.span.start},{e.span.stop})"
      pure true
  | .ok _ =>
      IO.println s!"reject {name} UNEXPECTED_OK"
      pure false

def runReport : IO Unit := do
  let mut ok := true
  for (name, src) in Fixtures.admittedCorpus do
    ok := (← admitLine name src) && ok
  for c in Fixtures.rejectCorpus do
    ok := (← rejectLine c.name c.source) && ok
  for c in Fixtures.syntaxRejects do
    ok := (← rejectLine c.name c.source) && ok
  let present ← match Census.rowSet Fixtures.admittedCorpus with
    | .ok rows => pure rows.size
    | .error e =>
        IO.eprintln s!"census ERROR {e.code}"
        IO.Process.exit 1
  let absentRows := Census.rowSetLenient Fixtures.rejectSources
  let absent := Census.specAbsent.foldl
    (fun n r => if absentRows.contains r then n + 1 else n) 0
  IO.println s!"census present={present} absent={absent}"
  if ok then pure () else IO.Process.exit 1

end Zjson.JsonSurface.Syntax.Contracts

/-- `lean --run` entry point: the report runs as its own process. -/
def main : IO Unit := Zjson.JsonSurface.Syntax.Contracts.runReport
