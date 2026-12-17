/-
The fixture-to-body check for the emitted next load: the admitted front-end
fixture `Surface.Fixtures.nodeNext` elaborates to the `.next` field return on
its pointer parameter, the transcribed segment `nextLoadFunction` is the single
`getelementptr` at `nextOffset` followed by the single `.ptr` load with no store,
and the segment runs to the null, successor, and short-read results on the
concrete placed memories. The fixture tie is the compiler-evaluated `#guard`;
the shape pin (`nextLoadShapePinned = true`), the instruction census
(`nextLoad_instrs`), and the null, successor, and short-read executions are
kernel-checked `example`s.
-/

import Zjson.Lowering.Load.Basic
import Zjson.Elab.Node
import Zjson.Surface.Fixtures
import Zjson.Surface.Parser

namespace Zjson.Lowering.Load.Checks

open LeanLLVM
open LeanLLVM.Refinement
open Zjson.Elab.Node
open Zjson.Lowering.Emit (paramName)
open Zjson.Surface.Record

/-- Whether a statement is exactly the elaborated `return n.next;`: the
block/sequence wrapper around the `ret` of the `.next` field read on parameter
0, whose tail is the empty skip. -/
def isNextFieldReturn : NodeStmt → Bool
  | .block _ inner => isNextFieldReturn inner
  | .seq _ (.ret _ (.field _ (.local _ 0 .ptr) .next)) (.skip _) => true
  | _ => false

/-- The admitted fixture elaborates to `nextOf`, one `*Node` parameter at
identifier 0, the `?*Node` return, and the `.next` field return body. -/
def nextFixtureElaborates : Bool :=
  match Surface.parse Surface.Fixtures.nodeNext with
  | .error _ => false
  | .ok m =>
      match Elab.Node.elaborateNode m with
      | .error _ => false
      | .ok nm =>
          nm.func.name == "nextOf" &&
          decide (nm.func.ret = .optPtr) &&
          decide (nm.func.params.length = 1) &&
          (match nm.func.params with
           | [p] => decide (p.ty = .ptr) && decide (p.id = 0)
           | _ => false) &&
          isNextFieldReturn nm.func.body

/-- An instruction that writes memory. -/
def isStore : Instr → Bool
  | .store .. => true
  | _ => false

/-- `nextLoadFunction` is the two-instruction segment: the entry block's `gep`
at `nextOffset` and `.ptr` load, the branch to the return block, and no store. -/
def nextLoadShapePinned : Bool :=
  nextLoadFunction.name == "nextOf" &&
  decide (nextLoadFunction.retTy = .ptr) &&
  decide (nextLoadFunction.params = [(paramName 0, .ptr)]) &&
  (match nextLoadFunction.blocks with
   | [b0, b1] =>
       decide (b0.name = "bb0") &&
       decide (b0.instrs = [.gep "%r0" (.int 8) (.reg (paramName 0))
                              (.imm (.int 64 nextOffset)),
                            .load "%r0" .ptr (.reg "%r0")]) &&
       decide (b0.term = .br "bb1") &&
       decide (b1.name = "bb1") &&
       decide (b1.instrs = []) &&
       decide (b1.term = .ret .ptr (some (.reg "%r0")))
   | _ => false) &&
  !((nextLoadFunction.blocks.flatMap (·.instrs)).any isStore)

#guard nextFixtureElaborates
#guard nextLoadShapePinned

/-- The complete shape pin is kernel-checked: the name, return type, parameter
list, both blocks, both terminators, the two instructions, and the absence of a
store. -/
example : nextLoadShapePinned = true := by decide

/-- The kernel-checked instruction census of the segment: the entry block's
`gep` at `nextOffset` and the `.ptr` load, with no store. -/
example :
    nextLoadFunction.blocks.flatMap (·.instrs) =
      [.gep "%r0" (.int 8) (.reg (paramName 0)) (.imm (.int 64 nextOffset)),
       .load "%r0" .ptr (.reg "%r0")] :=
  nextLoad_instrs

#guard decide (runFuel noCalls 2 nextLoadFunction
  (EntryState nextLoadFunction [.ptr nextLoadBase] nullMem 0) =
  some (.ret (some (.ptr 0)) nullMem))

#guard decide (runFuel noCalls 2 nextLoadFunction
  (EntryState nextLoadFunction [.ptr nextLoadBase] linkMem 0) =
  some (.ret (some (.ptr 80)) linkMem))

#guard decide (runFuel noCalls 2 nextLoadFunction
  (EntryState nextLoadFunction [.ptr nextLoadBase] shortMem 0) = some .ub)

/-- `nextLoad_run` at the initialized-null witness: every hypothesis is
discharged by a concrete placed fixture. -/
example :
    runFuel noCalls 2 nextLoadFunction
      (EntryState nextLoadFunction [.ptr (nextLoadPlacement.base 0 + 0)] nullMem 0) =
      some (.ret (some (.ptr nullAddress)) nullMem) :=
  nextLoad_null (codec := nextLoadCodec)
    (hE := nextEntry_fixture nextLoadPlacement (nextLoadHeap nullField) nullMem ⟨0, 0⟩ 0
      (nextLoadPlaced nullField))
    (hwidth := rfl)
    (hjust := nextLoad_justified nullField)
    (hread := by
      simpa [nextLoadPlacement, nextLoadCodec] using nextLoad_witness_reads.1)
    (hcodec := nextLoad_encoding_admits.1)

/-- `nextLoad_run` at the placed-successor witness: every hypothesis is
discharged by a concrete placed fixture, and the result is the placement's
successor address. -/
example :
    runFuel noCalls 2 nextLoadFunction
      (EntryState nextLoadFunction [.ptr (nextLoadPlacement.base 0 + 0)] linkMem 0) =
      some (.ret (some (.ptr (nextLoadPlacement.base 0 + 64))) linkMem) :=
  nextLoad_succ (codec := nextLoadCodec) (l := ⟨0, 64⟩)
    (hE := nextEntry_fixture nextLoadPlacement (nextLoadHeap linkField) linkMem ⟨0, 0⟩ 0
      (nextLoadPlaced linkField))
    (hwidth := rfl)
    (hjust := nextLoad_justified linkField)
    (hread := by
      simpa [nextLoadPlacement, nextLoadCodec] using nextLoad_witness_reads.2.1)
    (hcodec := nextLoad_encoding_admits.2.1)

/-- The short-read execution is kernel-checked as reaching modeled undefined
behavior. -/
example :
    runFuel noCalls 2 nextLoadFunction
      (EntryState nextLoadFunction [.ptr nextLoadBase] shortMem 0) = some .ub :=
  nextLoad_short_ub

end Zjson.Lowering.Load.Checks
