/-
The fixture-to-body check for the emitted reversal: the admitted front-end
fixture `Surface.Fixtures.nodeReverse` elaborates to the recorded node core, a
named transcription of that core returns the emitted body, and the body's
instructions are pinned in order with the old-link load before the new-link
store.
-/

import Zjson.Lowering.Reverse.Basic
import Zjson.Elab.NodeTests
import Zjson.Surface.Fixtures
import Zjson.Surface.Parser

namespace Zjson.Lowering.Reverse.Checks

open LeanLLVM
open LeanLLVM.Refinement
open Zjson.Elab.Node
open Zjson.Elab.NodeTests
open Zjson.Surface
open Zjson.Lowering.Load (targetAddress)
open Zjson.Lowering.Reverse
open Zjson.Representation

/-- The exact reversal body the front end admits: `prev = null`, `curr = head`,
the loop that reads `curr.next` before relinking it, and the return of `prev`. -/
def isReversalBody : NodeStmt → Bool
  | (.block _
  (.decl _ .var 1 .optPtr
    (.nullLit _)
    (.decl _ .var 2 .optPtr
      (.local _ 0 .optPtr)
      (.seq _
        (.while _
          (.cmp _ .ne
            (.local _ 2 .optPtr)
            (.nullLit _))
          (.block _
            (.decl _ .const 3 .ptr
              (.unwrap _
                (.local _ 2 .optPtr))
              (.decl _ .const 4 .optPtr
                (.field _
                  (.local _ 3 .ptr) .next)
                (.seq _
                  (.fieldStore _
                    (.local _ 3 .ptr) .next
                    (.local _ 1 .optPtr))
                  (.seq _
                    (.assign _ 1
                      (.coerceOpt _
                        (.local _ 3 .ptr)))
                    (.seq _
                      (.assign _ 2
                        (.local _ 4 .optPtr))
                      (.skip _))))))))
        (.seq _
          (.ret _
            (.local _ 1 .optPtr))
          (.skip _)))))) => true
  | _ => false

/-- The named transcription: the admitted `reverse` unit lowers to the emitted
body. This is a transcribed segment, not an automatic emitter; the front-end tie
is the `#guard` below. -/
def lowerReverse : NodeFunc → Option Function
  | ⟨_, "reverse", [⟨_, 0, .optPtr⟩], .optPtr, body⟩ =>
      if isReversalBody body then some emittedReverse else none
  | _ => none

/-- The admitted source elaborates to the recorded node core. -/
def reverseElaborates : Bool :=
  match Surface.parse Surface.Fixtures.nodeReverse with
  | .error _ => false
  | .ok m =>
      match Elab.Node.elaborateNode m with
      | .error _ => false
      | .ok nm => nm == expectedElab_nodeReverse

#guard reverseElaborates
#guard lowerReverse expectedElab_nodeReverse.func == some emittedReverse

/-- The complete shape pin of the emitted body: name, return type, parameter
list, the four blocks, the two header phis and null test, the body's two address
computations with the load before the store, the back edge, and the return. -/
def emittedReverseShapePinned : Bool :=
  emittedReverse.name == "reverse" &&
  decide (emittedReverse.retTy = .ptr) &&
  decide (emittedReverse.params = [("%p0", .ptr)]) &&
  (match emittedReverse.blocks with
   | [b0, b1, b2, b3] =>
       decide (b0.instrs = []) &&
       decide (b0.term = .br "bb1") &&
       decide (b1.instrs =
         [.phi "%r0" .ptr [("bb0", .imm .null), ("bb2", .reg "%r1")],
          .phi "%r1" .ptr [("bb0", .reg "%p0"), ("bb2", .reg "%r4")],
          .icmpPtr "%r2" .ne (.reg "%r1") (.imm .null)]) &&
       decide (b1.term = .condbr (.reg "%r2") "bb2" "bb3") &&
       decide (b2.instrs =
         [.gep "%r3" (.int 8) (.reg "%r1") (.imm (.int 64 8)),
          .load "%r4" .ptr (.reg "%r3"),
          .gep "%r5" (.int 8) (.reg "%r1") (.imm (.int 64 8)),
          .store .ptr (.reg "%r0") (.reg "%r5")]) &&
       decide (b2.term = .br "bb1") &&
       decide (b3.instrs = []) &&
       decide (b3.term = .ret .ptr (some (.reg "%r0")))
   | _ => false)

#guard emittedReverseShapePinned

/-- The kernel-checked shape pin. -/
example : emittedReverseShapePinned = true := by decide

/-- The kernel-checked instruction census, with the load before the store. -/
example :
    emittedReverse.blocks.flatMap (·.instrs) =
      [.phi "%r0" .ptr [("bb0", .imm .null), ("bb2", .reg "%r1")],
       .phi "%r1" .ptr [("bb0", .reg "%p0"), ("bb2", .reg "%r4")],
       .icmpPtr "%r2" .ne (.reg "%r1") (.imm .null),
       .gep "%r3" (.int 8) (.reg "%r1") (.imm (.int 64 8)),
       .load "%r4" .ptr (.reg "%r3"),
       .gep "%r5" (.int 8) (.reg "%r1") (.imm (.int 64 8)),
       .store .ptr (.reg "%r0") (.reg "%r5")] :=
  emittedReverse_instrs

/-- The admitted body's shape is kernel-checkable at the recorded elaboration. -/
example : isReversalBody expectedElab_nodeReverse.func.body = true := by decide

/-- The two-node witness runs to the reversed head in seven steps, ending at the
relinked memory. -/
example :
    runFuel noCalls 7 emittedReverse (EntryState emittedReverse [.ptr revBase] revMem 0) =
      some (.ret (some (.ptr (revBase + 64))) revFinalMem) := by
  decide

/-- The emitted body meets the reversal contract at the two-node witness. -/
example : Satisfies noCalls emittedReverse
    (reversalContract revCodec revPlacement revHeap ⟨0, 0⟩ [7, 9] revNodes) :=
  reverse_satisfies _ _ _ _ _ _

/-- The contract's explicit run at the two-node witness completes at the
todo-length budget and returns the placed reversed head. -/
example : ∃ m : Mem,
    runFuel noCalls (2 * revNodes.length + 3) emittedReverse
        (EntryState emittedReverse [.ptr revBase] revMem 0) =
      some (.ret (some (.ptr (revBase + 64))) m) := by
  have hpre : ReversalPre revCodec revPlacement revHeap ⟨0, 0⟩ [7, 9] revNodes
      [.ptr revBase] revMem 0 :=
    ⟨rfl, revPlaced, revListEnc, revNodeValid, revPlacedNonzero, revCodecPlacesOn⟩
  obtain ⟨m, hrun, -⟩ := reverse_run revCodec revPlacement revHeap ⟨0, 0⟩ [7, 9] revNodes
    [.ptr revBase] revMem 0 hpre
  exact ⟨m, by simpa [revNodes, optHead, revPlacement, revBase, targetAddress] using hrun⟩

end Zjson.Lowering.Reverse.Checks
