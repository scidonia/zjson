/-
The demo driver: print the lowered demo module as textual LLVM IR on stdout.

A lowering error is reported on stderr and exits nonzero, so the check script
can tell a refused program from an emitted one by the exit status.
-/

import Zjson.Lowering.Emit.Demo
import LeanLLVM.Printer

open Zjson.Lowering.Emit
open LeanLLVM

/-- Print the demo module, or the lowering error and exit 1. -/
def main : IO Unit := do
  match demoModule with
  | .ok m => IO.print (Module.render m)
  | .error e => do
      IO.eprintln (repr e)
      IO.Process.exit 1
