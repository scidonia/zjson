/-
Print the packaged reversal module as textual LLVM IR on stdout.

Run under `lake env lean --run`. Only the module text reaches stdout, so a
redirect of this program is the IR artifact the manifest hashes.
-/
import Zjson.Artifact.Pointer.Module
import LeanLLVM.Printer

open LeanLLVM

def main : IO Unit :=
  IO.print (Module.render Zjson.Artifact.Pointer.reverseModule)
