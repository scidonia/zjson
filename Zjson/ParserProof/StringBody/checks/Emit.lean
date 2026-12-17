/-
Print the defined-body table as TSV for the native harness.

Columns, tab separated:

  name  doc  quote  close  xp  ret  reason  off  xj  model-ret  model-reason  model-off

`doc` and `xp` are comma-separated decimal lists; an absent `reason`/`off` is
`-`. The model columns come from `bodyVerdict`; the expected columns come from
`Checks.rows`. `checks/body.sh` drives the pinned C validator over the same rows
and compares its observation with both.

Run from the repository root:

  lake env lean --run Zjson/ParserProof/StringBody/checks/Emit.lean
-/
import Zjson.ParserProof.StringBody.Checks

namespace Zjson.ParserProof.StringBody

/-- A decimal, comma-separated rendering of a byte/entry list. -/
def renderList (l : List Nat) : String :=
  String.intercalate "," (l.map toString)

/-- A decimal rendering, or `-` for an absent answer. -/
def renderOption : Option Nat → String
  | none => "-"
  | some n => toString n

/-- One TSV row. -/
def renderRow (r : Row) : String :=
  String.intercalate "\t"
    [ r.name
    , renderList r.doc
    , toString r.quote
    , toString r.close
    , renderList r.xp
    , toString r.ret
    , renderOption r.reason
    , renderOption r.off
    , toString r.xj
    , toString (modelRet r.doc r.quote r.close)
    , renderOption (modelReason r.doc r.quote r.close)
    , renderOption (modelOff r.doc r.quote r.close)
    ]

end Zjson.ParserProof.StringBody

/-- Print the table, one row per line. -/
def main : IO Unit := do
  for r in Zjson.ParserProof.StringBody.rows do
    IO.println (Zjson.ParserProof.StringBody.renderRow r)
