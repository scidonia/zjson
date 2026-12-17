/-
The lowering checks: structural assertions over the demo functions, evaluated
when this module builds.

Each `#guard` is separate, so a failure names its own line. The checks cover the
demo programs' admission, the emitted instruction fragment, phi edges against
the control-flow graph, the printed module's assembly-facing shape, and the
printer/parser round trip.
-/

import Zjson.Lowering.Emit.Demo
import LeanLLVM.Printer
import LeanLLVM.Parser

namespace Zjson.Lowering.Emit

open LeanLLVM

/-- The lowered function, when lowering succeeded. -/
def lowered? (f : Core.Func) : Option Function :=
  match lower f with
  | .ok g => some g
  | .error _ => none

/-- Every instruction of a function, in block order. -/
def instrsOf (f : Function) : List Instr :=
  f.blocks.flatMap (·.instrs)

/-- The blocks with an edge to `name`. -/
def blockPreds (f : Function) (name : String) : List String :=
  f.blocks.flatMap fun b =>
    (b.term.targets.filter (fun t => t == name)).map fun _ => b.name

/-- How often a string occurs in a list. -/
def countStr (s : String) (xs : List String) : Nat :=
  xs.foldl (fun n x => if x == s then n + 1 else n) 0

/-- Equality of two label lists as multisets. -/
def sameMultiset (xs ys : List String) : Bool :=
  xs.all (fun x => countStr x xs == countStr x ys) &&
  ys.all (fun y => countStr y ys == countStr y xs)

/-- Every phi names each predecessor exactly once, and its incoming labels are
exactly its block's predecessor edges. -/
def phiOk (f : Function) : Bool :=
  f.blocks.all fun b =>
    b.instrs.all fun i =>
      match i with
      | .phi _ _ inc =>
          let labels := inc.map (·.1)
          (labels.eraseDups.length == labels.length) &&
          sameMultiset labels (blockPreds f b.name)
      | _ => true

/-- The comparison predicates the fragment admits. -/
def admittedPred : IPred → Bool
  | .eq | .ne | .ult | .ule | .ugt | .uge => true
  | _ => false

/-- The instruction fragment the lowering emits: unflagged `add`/`sub`, a
fragment predicate comparison, `zext`, `i8` load and store, an `i8` GEP, and a
phi. -/
def admittedInstr : Instr → Bool
  | .binop _ op _ _ _ => decide (op = .add) || decide (op = .sub)
  | .icmp _ p _ _ _ => admittedPred p
  | .zext .. => true
  | .load _ (.int 8) _ => true
  | .store (.int 8) _ _ => true
  | .gep _ (.int 8) _ _ => true
  | .phi .. => true
  | _ => false

/-- A substring test: the needle occurs when splitting on it yields more than
one piece. -/
def mentions (needle haystack : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- The number of instructions satisfying a predicate. -/
def countInstr (p : Instr → Bool) (is : List Instr) : Nat :=
  (is.filter p).length

/-- An `i8` GEP. -/
def isGep8 : Instr → Bool
  | .gep _ (.int 8) _ _ => true
  | _ => false

/-- An `i8` load. -/
def isLoad8 : Instr → Bool
  | .load _ (.int 8) _ => true
  | _ => false

/-- An `i8` store. -/
def isStore8 : Instr → Bool
  | .store (.int 8) _ _ => true
  | _ => false

/-- An `i8` unsigned-inequality comparison. -/
def isIcmp8Ne : Instr → Bool
  | .icmp _ .ne 8 _ _ => true
  | _ => false

/-- An `i64` unsigned-less-than comparison. -/
def isIcmp64Ult : Instr → Bool
  | .icmp _ .ult 64 _ _ => true
  | _ => false

/-- A zero extension from `wIn` to `wOut`. -/
def isZext (wIn wOut : Nat) : Instr → Bool
  | .zext _ a b _ => a == wIn && b == wOut
  | _ => false

-- F1: the demo set is admitted core and lowers without error.
#guard demoFuncs.all (fun f => f.wf)
#guard demoFuncs.all (fun f => (lowered? f).isSome)

-- F2: every lowered function is structurally well formed.
#guard demoFuncs.all fun f =>
  match lowered? f with
  | some g => g.wf
  | none => false

-- F3: every phi covers exactly its block's predecessor edges.
#guard demoFuncs.all fun f =>
  match lowered? f with
  | some g => phiOk g
  | none => false

-- F4: the slice copy's return, parameter ABI, double-entry header, and one
-- instruction of each shape.
#guard match lowered? packNonzero with
  | some g =>
      decide (g.retTy = .int 64) &&
      decide (g.params = [("%p0", .ptr), ("%p0_len", .int 64),
                          ("%p1", .ptr), ("%p1_len", .int 64)]) &&
      (match g.findBlock "bb1" with
       | some h =>
           (h.instrs.filter (fun i => i.isPhi)).length == 2 &&
           (h.instrs.filter fun i =>
              match i with
              | .phi _ ty _ => decide (ty = .int 64)
              | _ => false).length == 2
       | none => false) &&
      countInstr isGep8 (instrsOf g) == 2 &&
      countInstr isLoad8 (instrsOf g) == 1 &&
      countInstr isStore8 (instrsOf g) == 1 &&
      countInstr isIcmp8Ne (instrsOf g) == 1 &&
      countInstr isIcmp64Ult (instrsOf g) == 1
  | none => false

-- F5: the three widening coercions are zero extensions, and the identity
-- coercions emit nothing.
#guard match lowered? coercions with
  | some g =>
      let is := instrsOf g
      is.any (isZext 8 32) && is.any (isZext 8 64) && is.any (isZext 32 64) &&
      is.length == 5 &&
      is.all (fun i => match i with | .zext .. => true | _ => false) &&
      !is.any (fun i => match i with | .zext _ a _ _ => a == 64 | _ => false)
  | none => false

-- F6: the subslice emits its offset GEP and length subtraction, and nothing
-- else.
#guard match lowered? viewLen with
  | some g =>
      match instrsOf g with
      | [.gep _ (.int 8) _ _, .binop _ .sub 64 _ _] => true
      | _ => false
  | none => false

-- F7: wrapping and plain arithmetic both print as `add`, subtraction as `sub`,
-- and no other binary operation occurs.
#guard match lowered? arith with
  | some g =>
      let ops := (instrsOf g).filterMap fun i =>
        match i with
        | .binop _ op _ _ _ => some op
        | _ => none
      ops.all (fun op => decide (op = .add) || decide (op = .sub)) &&
      ops.length == 4 &&
      (ops.filter (fun op => decide (op = .add))).length == 3 &&
      (ops.filter (fun op => decide (op = .sub))).length == 1
  | none => false

-- F8: the six comparison predicates appear in the demo's order.
#guard match lowered? cmpAll with
  | some g =>
      let preds := (instrsOf g).filterMap fun i =>
        match i with
        | .icmp _ p _ _ _ => some p
        | _ => none
      decide (preds = [.eq, .ne, .ult, .ule, .ugt, .uge])
  | none => false

-- F9: both arms return, the condition is an `i1` register, and the addition is
-- at `i32`.
#guard match lowered? literals with
  | some g =>
      (g.blocks.filter (fun b =>
        match b.term with
        | .ret _ _ => true
        | _ => false)).length == 2 &&
      (instrsOf g).any (fun i =>
        match i with
        | .binop _ .add 32 _ _ => true
        | _ => false) &&
      g.blocks.all (fun b =>
        match b.term with
        | .condbr c _ _ =>
            match c with
            | .reg n => decide (g.regType n = some (.int 1))
            | .imm (.int 1 _) => true
            | _ => false
        | _ => true)
  | none => false

-- F10: `block` and `skip` emit nothing, leaving one block with a `ret`.
#guard match lowered? blocksSkip with
  | some g =>
      g.blocks.length == 1 &&
      g.blocks.all (fun b =>
        b.instrs.isEmpty &&
        (match b.term with
         | .ret _ (some _) => true
         | _ => false))
  | none => false

-- F11: one join phi for the local both arms assign, typed `i64`, with the join's
-- exactly two predecessors.
#guard match lowered? mutate with
  | some g =>
      match g.findBlock "bb3" with
      | some j =>
          let phis := j.instrs.filter (fun i => i.isPhi)
          phis.length == 1 &&
          (match phis with
           | [i] =>
               match i with
               | .phi _ ty inc =>
                   decide (ty = .int 64) &&
                   sameMultiset (inc.map (·.1)) (blockPreds g "bb3")
               | _ => false
           | _ => false)
      | none => false
  | none => false

-- F12: every emitted instruction and terminator is in the admitted fragment.
#guard demoFuncs.all fun f =>
  match lowered? f with
  | some g =>
      (instrsOf g).all admittedInstr &&
      g.blocks.all (fun b =>
        match b.term with
        | .ret .. => true
        | .br .. => true
        | .condbr .. => true
        | .unreachable => true)
  | none => false

/-- Printing and re-parsing a one-function module gives that module back. -/
def roundTripOk (g : Function) : Bool :=
  match parseModule (Module.render { decls := [], functions := [g] }) with
  | .ok m => decide (m = ({ decls := [], functions := [g] } : Module))
  | .error _ => false

-- F13: printing and re-parsing each lowered function agree.
#guard demoFuncs.all fun f =>
  match lowered? f with
  | some g => roundTripOk g
  | none => false

-- F14: the forbidden-token detector is sensitive, and the printed module
-- contains none of the forbidden tokens.
#guard mentions "inbounds" "getelementptr inbounds"
#guard match demoModule with
  | .ok m =>
      let t := Module.render m
      !(mentions "inbounds" t) && !(mentions "nsw" t) && !(mentions "nuw" t) &&
      !(mentions "noalias" t) && !(mentions "tbaa" t)
  | .error _ => false

end Zjson.Lowering.Emit
