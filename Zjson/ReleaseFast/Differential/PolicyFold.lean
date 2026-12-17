/-
# The model-side composition of the policy body step over the full walk

N1's `Policy.policyBodyFull` runs the policy scan on a string body after the
body verdict accepts and before the `TAG_STRING` push. `walkFull` runs the
source-scan body step with no policy arm, so its tape records exactly the
strings whose bodies validated and were pushed, in document order.

`policyFold` composes the policy step over that tape: when the compiled
validate-only policy arm is selected (`validateOnly && policy && anyHi`, the
same gate as `Policy/Adapter.lean`), it walks the tape in order, decodes each
packed record (`tag` bits 0-3, `start` bits 4-33, `stop` bits 34-63), and scans
the first `TAG_STRING` record's source body with `policyScan`. The first body
holding a raw noncharacter aborts with the pinned refusal pair
`(start + 1 + at)` / `(start + 1)`; otherwise the walk's `FullOut` is returned
unchanged.

The composition rests on the N1 lemmas in `Policy/Refusal.lean` and
`Policy/Adapter.lean`; it adds no theorem of its own. It is a model-side
composition, not the compiled adapter's opaque exposure.
-/
import Zjson.ReleaseFast.Policy.Adapter
import Zjson.ParserProof.ModelFull.GapTrailing

set_option autoImplicit false

namespace Zjson.ReleaseFast.Differential

open Zjson.ParserProof.Core
open Zjson.ParserProof.ModelFull
open Zjson.ReleaseFast.Policy

/-- The first policy abort over the tape, in document order, as the pair
`(refusal offset, internal sink-abort offset)`: the first `TAG_STRING` record
whose body span holds a raw noncharacter. Non-string records and clean bodies
are skipped. -/
def policyFoldTape (doc : List Nat) : List Nat → Option (Nat × Nat)
  | [] => none
  | w :: rest =>
      let tag := w &&& 0xF
      let start := (w >>> 4) &&& 0x3FFFFFFF
      let stop := (w >>> 34) &&& 0x3FFFFFFF
      if tag = TAG_STRING then
        if 0 < stop ∧ stop - 1 < doc.length then
          let scan := policyScan doc start (stop - 1)
          if scan.nonchar = true then
            some (start + 1 + scan.nc, start + 1)
          else policyFoldTape doc rest
        else policyFoldTape doc rest
      else policyFoldTape doc rest

/-- The policy body step composed over `walkFull`'s tape, gated by the compiled
validate-only policy arm and the runtime `any_hi` flag. -/
def policyFold (cfg : WalkConfig) (o : FullOut) : FullOut :=
  if (cfg.validateOnly && cfg.policy && o.state.anyHi) = true then
    match policyFoldTape o.state.doc o.state.tape with
    | some (refuse, internal) => abortOut o.state o.k refuse internal
    | none => o
  else o

end Zjson.ReleaseFast.Differential
