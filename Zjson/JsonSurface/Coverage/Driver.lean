/-
IO driver for the fragment coverage check.

Takes two arguments, `⟨display-root⟩ ⟨scan-root⟩`. `scan-root` is a file or a
directory that is read; `display-root` is the path text printed in anchors. A
directory is walked recursively for `.zig` files, which are sorted bytewise
before any output, so the `## files` and `## constructs` sections reproduce the
pinned census.

The process prints three sections (`## files`, `## constructs`, `## coverage`)
and exits 0 when no uncovered item and no unresolved row is found, 1 when one
is found, and 2 on a usage error. Top-level items are split and parsed
independently; within one item `parse` is first-error, so a designated form
still stops that item before any later construct. A designated item is a
deliberate refusal, not a failure. The census still counts all 47 rows across
the whole source. Files are read as UTF-8; an I/O failure propagates.
-/

import Zjson.JsonSurface.Coverage.Classify

namespace Zjson.JsonSurface.Coverage

open Zjson.JsonSurface.Syntax

/-! ## Listing and reading -/

/-- The `.zig` files under `dir`, as paths relative to it, recursively. -/
partial def listZigFiles (dir : System.FilePath) (rel : String) :
    IO (Array String) := do
  let entries ← dir.readDir
  let mut out : Array String := #[]
  for e in entries do
    let path := e.path
    if ← path.isDir then
      out := out ++ (← listZigFiles path (rel ++ e.fileName ++ "/"))
    else if e.fileName.endsWith ".zig" then
      out := out.push (rel ++ e.fileName)
  return out

/-- The inputs to classify: printed path and filesystem path. -/
structure InputFile where
  display : String
  path : String

/-- Enumerate the inputs for one driver invocation. A directory is walked and
sorted; a file is taken as given, printed under `display-root`. -/
def resolveInputs (displayRoot scanRoot : String) : IO (Array InputFile) := do
  let p : System.FilePath := scanRoot
  if ← p.isDir then
    let rels ← listZigFiles p ""
    let sorted : Array String := rels.qsort (fun a b => a < b)
    pure (sorted.map (fun rel =>
      { display := displayRoot ++ "/" ++ rel
        path := scanRoot ++ "/" ++ rel }))
  else
    pure #[{ display := displayRoot, path := scanRoot }]

/-! ## Table shape -/

/-- Left-justify `s` in `w` columns. -/
def padRight (w : Nat) (s : String) : String :=
  s ++ String.ofList (List.replicate (w - s.length) ' ')

/-- Right-justify `s` in `w` columns. -/
def padLeft (w : Nat) (s : String) : String :=
  String.ofList (List.replicate (w - s.length) ' ') ++ s

/-- One `## constructs` row, with `scan.sh`'s widths. -/
def constructLine (row : String) (count : Nat) (anchor : String) : String :=
  s!"{padRight 14 row} {padLeft 5 (toString count)}  {anchor}"

/-- One occurrence paired with the report path it came from. -/
abbrev Located := String × Occurrence

/-- All occurrences of all reports, in report order then source order. -/
def flatten (reports : Array SourceReport) : Array Located :=
  reports.foldl (fun acc r => acc ++ r.occurrences.map (fun o => (r.path, o))) #[]

/-- The first anchor of a row across the corpus. -/
def firstAnchor (located : Array Located) (row : String) : Option (String × Nat) :=
  match located.find? (fun p => p.2.row == row) with
  | some (path, o) => some (path, o.line)
  | none => none

/-- The occurrences of one row, in corpus order. -/
def rowSites (located : Array Located) (row : String) : Array Located :=
  located.filter (fun p => p.2.row == row)

/-- The coverage status of one census row. A designated row is absent by
definition; an absent row's occurrences do not change its status. For a
present row, `unresolved` wins over `admitted`, and `unused` applies only when
the row never occurs. -/
def rowStatus (located : Array Located) (row : String) : Status :=
  match codeOfRow row with
  | some code => .designated row code
  | none =>
      let sites := rowSites located row
      if sites.isEmpty then .unused
      else if sites.any (fun p => p.2.kind == Status.unresolved) then .unresolved
      else .admitted

/-- A coverage-section row line. -/
def coverLine (row : String) (st : Status) : String :=
  match st with
  | .admitted => s!"{row} admitted"
  | .unused => s!"{row} unused"
  | .unresolved => s!"{row} unresolved"
  | .designated _ code => s!"{row} designated {code}"
  | .uncovered name => s!"{row} uncovered {name}"

/-- The `designated`/`uncovered` occurrence lines of a run. -/
def occurrenceLines (located : Array Located) (reports : Array SourceReport) :
    Array String :=
  let designated := located.filterMap (fun p =>
    match p.2.kind with
    | .designated form code => some s!"designated {form} {code} {p.1}:{p.2.line}"
    | _ => none)
  let uncovered := reports.foldl (fun acc r =>
    acc ++ r.uncovered.map (fun o => s!"uncovered {o.row} {r.path}:{o.line}")) #[]
  designated ++ uncovered

/-- The run's summary line. -/
def summaryLine (located : Array Located) (reports : Array SourceReport) : String :=
  let admitted := scanRowOrder.foldl (fun n row =>
    if rowStatus located row == Status.admitted then n + 1 else n) 0
  let designated := located.foldl (fun n p =>
    match p.2.kind with
    | .designated _ _ => n + 1
    | _ => n) 0
  let uncovered := reports.foldl (fun n r => n + r.uncovered.size) 0
  s!"coverage rows={scanRowOrder.size} present={Census.specAdmitted.size} \
absent={Census.specAbsent.size} admitted={admitted} \
designated_occurrences={designated} uncovered_occurrences={uncovered}"

/-! ## Run -/

/-- Classify every input, print the three sections, and return whether the
corpus is covered. -/
def run (displayRoot scanRoot : String) : IO Bool := do
  let inputs ← resolveInputs displayRoot scanRoot
  let mut reports : Array SourceReport := #[]
  for f in inputs do
    let src ← IO.FS.readFile f.path
    reports := reports.push (classifySource f.display src)
  let located := flatten reports

  IO.println "## files"
  for f in inputs do
    IO.println f.display
  IO.println ""
  IO.println "## constructs"
  for row in scanRowOrder do
    let count := (rowSites located row).size
    let anchor := match firstAnchor located row with
      | some (path, line) => s!"{path}:{line}"
      | none => "-"
    IO.println (constructLine row count anchor)
  IO.println "## coverage"
  for row in scanRowOrder do
    IO.println (coverLine row (rowStatus located row))
  for line in occurrenceLines located reports do
    IO.println line
  IO.println (summaryLine located reports)

  let unresolved := scanRowOrder.any (fun row => rowStatus located row == Status.unresolved)
  let uncovered := reports.any (fun r => !r.uncovered.isEmpty)
  pure (!unresolved && !uncovered)

end Zjson.JsonSurface.Coverage

/-- `lean --run` entry point. -/
def main (args : List String) : IO Unit := do
  match args with
  | [displayRoot, scanRoot] =>
      if ← Zjson.JsonSurface.Coverage.run displayRoot scanRoot then
        pure ()
      else
        IO.Process.exit 1
  | _ =>
      IO.eprintln "usage: Driver <display-root> <scan-root>"
      IO.Process.exit 2
