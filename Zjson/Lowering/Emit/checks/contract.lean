/-
The acceptance check for the lowering, from outside it: an external IR consumer
lowers thirteen core functions, judges the returned `LLVM.Function` values, and
judges the `.ll` text the printer gives them.

The fixtures are this file's own, so the check measures `lower` and the printer
rather than the demo module. Each fixture is lowered once and the resulting
`Function` is reused for every assertion and for the printed module. Each
assertion reads a parsed structure rather than the presence of a token: the
instruction fragment, the parameter ABI, the phi edges recomputed from the
control-flow graph, the slice SSA pairs at a join and a loop header, the GEP
index operands and the subslice operand order and reuse, the join-phi
cardinality, the header phi count and condition placement, the fall-off closure,
the printer/parser round trip, and the forbidden-token scan, whose affirmative
control runs in the same process. A failure names the assertion and exits
nonzero; success prints the module text for the wrapper's assembler and
verifier steps.
-/

import Zjson.Lowering.Emit.Function
import Zjson.Lowering.Emit.Basic
import LeanLLVM.Printer
import LeanLLVM.Parser

namespace Zjson.Lowering.Emit.Contract

open LeanLLVM

/-- The span of every constructed node; these fixtures carry no source text. -/
private def sp : Core.Span := ⟨0, 0⟩

/-- Copy the nonzero bytes of a source slice into a destination slice, counting
what was written. Slice parameters, a loop, a byte load and store, and a
conditional. -/
def pz : Core.Func :=
  { span := sp
    name := "pz"
    params :=
      [ { span := sp, id := 0, ty := .sliceConstU8 },
        { span := sp, id := 1, ty := .sliceU8 } ]
    ret := .usize
    body :=
      .decl sp .var 2 .usize (.usizeLit sp 0)
        (.decl sp .var 3 .usize (.usizeLit sp 0)
          (.seq sp
            (.while sp
              (.cmp sp .lt (.local sp 2 .usize) (.len sp (.local sp 0 .sliceConstU8)))
              (.seq sp
                (.decl sp .const 4 .u8
                  (.loadByte sp (.local sp 0 .sliceConstU8) (.local sp 2 .usize))
                  (.ite sp
                    (.cmp sp .ne (.local sp 4 .u8) (.u8Lit sp 0))
                    (.seq sp
                      (.store sp (.local sp 1 .sliceU8) (.local sp 3 .usize)
                        (.local sp 4 .u8))
                      (.assign sp 3 (.add sp (.local sp 3 .usize) (.usizeLit sp 1))))
                    (.skip sp)))
                (.assign sp 2 (.add sp (.local sp 2 .usize) (.usizeLit sp 1)))))
            (.ret sp (.local sp 3 .usize)))) }

/-- Every admitted coercion, including the three that emit no instruction. -/
def widen : Core.Func :=
  { span := sp
    name := "widen"
    params :=
      [ { span := sp, id := 0, ty := .u8 },
        { span := sp, id := 1, ty := .u32 },
        { span := sp, id := 2, ty := .u64 },
        { span := sp, id := 3, ty := .usize },
        { span := sp, id := 4, ty := .sliceU8 } ]
    ret := .u64
    body :=
      .decl sp .const 5 .u32 (.coerce sp .u8ToU32 (.local sp 0 .u8))
        (.decl sp .const 6 .u64 (.coerce sp .u8ToU64 (.local sp 0 .u8))
          (.decl sp .const 7 .usize (.coerce sp .u8ToUsize (.local sp 0 .u8))
            (.decl sp .const 8 .u64 (.coerce sp .u32ToU64 (.local sp 1 .u32))
              (.decl sp .const 9 .usize (.coerce sp .u32ToUsize (.local sp 1 .u32))
                (.decl sp .const 10 .usize (.coerce sp .u64ToUsize (.local sp 2 .u64))
                  (.decl sp .const 11 .sliceConstU8
                    (.coerce sp .sliceU8ToConst (.local sp 4 .sliceU8))
                    (.ret sp (.coerce sp .usizeToU64 (.local sp 3 .usize))))))))) }

/-- The length of the subslice `s[lo..hi]`. -/
def view : Core.Func :=
  { span := sp
    name := "view"
    params :=
      [ { span := sp, id := 0, ty := .sliceU8 },
        { span := sp, id := 1, ty := .usize },
        { span := sp, id := 2, ty := .usize } ]
    ret := .usize
    body :=
      .decl sp .const 3 .sliceU8
        (.subslice sp (.local sp 0 .sliceU8) (.local sp 1 .usize) (.local sp 2 .usize))
        (.ret sp (.len sp (.local sp 3 .sliceU8))) }

/-- Wrapping and plain arithmetic at two widths. -/
def carry : Core.Func :=
  { span := sp
    name := "carry"
    params :=
      [ { span := sp, id := 0, ty := .u32 },
        { span := sp, id := 1, ty := .u32 },
        { span := sp, id := 2, ty := .u64 },
        { span := sp, id := 3, ty := .u64 } ]
    ret := .u64
    body :=
      .decl sp .var 4 .u32 (.addWrap sp (.local sp 0 .u32) (.local sp 1 .u32))
        (.decl sp .var 5 .u64 (.sub sp (.local sp 2 .u64) (.local sp 3 .u64))
          (.seq sp
            (.assign sp 4 (.add sp (.local sp 4 .u32) (.local sp 1 .u32)))
            (.ret sp (.add sp (.local sp 5 .u64)
              (.coerce sp .u32ToU64 (.local sp 4 .u32)))))) }

/-- All six comparison predicates, with `ge` as the result. -/
def preds : Core.Func :=
  { span := sp
    name := "preds"
    params :=
      [ { span := sp, id := 0, ty := .u32 },
        { span := sp, id := 1, ty := .u32 } ]
    ret := .bool
    body :=
      .decl sp .const 2 .bool (.cmp sp .eq (.local sp 0 .u32) (.local sp 1 .u32))
        (.decl sp .const 3 .bool (.cmp sp .ne (.local sp 0 .u32) (.local sp 1 .u32))
          (.decl sp .const 4 .bool (.cmp sp .lt (.local sp 0 .u32) (.local sp 1 .u32))
            (.decl sp .const 5 .bool (.cmp sp .le (.local sp 0 .u32) (.local sp 1 .u32))
              (.decl sp .const 6 .bool (.cmp sp .gt (.local sp 0 .u32) (.local sp 1 .u32))
                (.ret sp (.cmp sp .ge (.local sp 0 .u32) (.local sp 1 .u32))))))) }

/-- A literal at every width, with both arms returning. -/
def lits : Core.Func :=
  { span := sp
    name := "lits"
    params := [ { span := sp, id := 0, ty := .u8 } ]
    ret := .usize
    body :=
      .decl sp .const 1 .bool (.boolLit sp true)
        (.decl sp .const 2 .u8 (.u8Lit sp 9)
          (.decl sp .const 3 .u32 (.u32Lit sp 7)
            (.decl sp .const 4 .u64 (.u64Lit sp 18446744073709551615)
              (.decl sp .const 5 .usize (.usizeLit sp 3)
                (.decl sp .const 6 .bool
                  (.cmp sp .eq (.local sp 1 .bool) (.boolLit sp true))
                  (.ite sp (.local sp 6 .bool)
                    (.ret sp (.add sp (.local sp 5 .usize)
                      (.coerce sp .u8ToUsize (.local sp 2 .u8))))
                    (.ret sp (.coerce sp .u64ToUsize (.local sp 4 .u64))))))))) }

/-- A block around a skip, then the identity. -/
def scopes : Core.Func :=
  { span := sp
    name := "scopes"
    params := [ { span := sp, id := 0, ty := .usize } ]
    ret := .usize
    body :=
      .seq sp (.block sp (.skip sp)) (.ret sp (.local sp 0 .usize)) }

/-- A conditional whose arms both assign the same local. -/
def join : Core.Func :=
  { span := sp
    name := "join"
    params := [ { span := sp, id := 0, ty := .usize } ]
    ret := .usize
    body :=
      .decl sp .var 1 .usize (.usizeLit sp 0)
        (.seq sp
          (.ite sp (.cmp sp .eq (.local sp 0 .usize) (.usizeLit sp 0))
            (.assign sp 1 (.usizeLit sp 1))
            (.assign sp 1 (.usizeLit sp 2)))
          (.ret sp (.local sp 1 .usize))) }

/-- A slice local assigned in both arms of a conditional and in a loop body: the
join and the loop header carry the slice as a pointer and a length. -/
def slicecarry : Core.Func :=
  { span := sp
    name := "slicecarry"
    params :=
      [ { span := sp, id := 0, ty := .sliceU8 },
        { span := sp, id := 1, ty := .usize },
        { span := sp, id := 2, ty := .bool } ]
    ret := .usize
    body :=
      .decl sp .var 3 .sliceU8 (.local sp 0 .sliceU8)
        (.seq sp
          (.ite sp (.local sp 2 .bool)
            (.assign sp 3 (.subslice sp (.local sp 3 .sliceU8)
              (.usizeLit sp 0) (.len sp (.local sp 3 .sliceU8))))
            (.assign sp 3 (.subslice sp (.local sp 3 .sliceU8)
              (.usizeLit sp 0) (.len sp (.local sp 3 .sliceU8)))))
          (.decl sp .var 4 .usize (.usizeLit sp 0)
            (.seq sp
              (.while sp (.cmp sp .lt (.local sp 4 .usize) (.local sp 1 .usize))
                (.seq sp
                  (.assign sp 3 (.subslice sp (.local sp 3 .sliceU8)
                    (.usizeLit sp 0) (.len sp (.local sp 3 .sliceU8))))
                  (.assign sp 4 (.add sp (.local sp 4 .usize) (.usizeLit sp 1)))))
              (.ret sp (.len sp (.local sp 3 .sliceU8)))))) }

/-- A conditional whose then arm returns, so the join's fresh block is the edge
that reaches it. -/
def retarm : Core.Func :=
  { span := sp
    name := "retarm"
    params := [ { span := sp, id := 0, ty := .usize } ]
    ret := .usize
    body :=
      .decl sp .var 1 .usize (.usizeLit sp 0)
        (.seq sp
          (.ite sp (.cmp sp .eq (.local sp 0 .usize) (.usizeLit sp 0))
            (.ret sp (.local sp 1 .usize))
            (.assign sp 1 (.usizeLit sp 5)))
          (.ret sp (.local sp 1 .usize))) }

/-- A load consumed by an addition, a store indexed by `j`, and both byte GEPs
over the slice parameter. -/
def indexing : Core.Func :=
  { span := sp
    name := "indexing"
    params :=
      [ { span := sp, id := 0, ty := .sliceU8 },
        { span := sp, id := 1, ty := .usize },
        { span := sp, id := 2, ty := .usize } ]
    ret := .u8
    body :=
      .decl sp .var 4 .u8
        (.loadByte sp (.local sp 0 .sliceU8) (.local sp 1 .usize))
        (.seq sp
          (.store sp (.local sp 0 .sliceU8) (.local sp 2 .usize) (.u8Lit sp 7))
          (.seq sp
            (.assign sp 4 (.add sp (.local sp 4 .u8) (.u8Lit sp 1)))
            (.ret sp (.local sp 4 .u8)))) }

/-- A subslice whose pointer and length are then used by a store, a load, and a
nested subslice. -/
def subuse : Core.Func :=
  { span := sp
    name := "subuse"
    params :=
      [ { span := sp, id := 0, ty := .sliceU8 },
        { span := sp, id := 1, ty := .usize },
        { span := sp, id := 2, ty := .usize },
        { span := sp, id := 3, ty := .usize },
        { span := sp, id := 4, ty := .usize } ]
    ret := .usize
    body :=
      .decl sp .const 5 .sliceU8
        (.subslice sp (.local sp 0 .sliceU8) (.local sp 1 .usize) (.local sp 2 .usize))
        (.seq sp
          (.store sp (.local sp 5 .sliceU8) (.local sp 3 .usize) (.u8Lit sp 7))
          (.decl sp .const 6 .u8
            (.loadByte sp (.local sp 5 .sliceU8) (.usizeLit sp 0))
            (.decl sp .const 7 .sliceU8
              (.subslice sp (.local sp 5 .sliceU8) (.usizeLit sp 0) (.local sp 4 .usize))
              (.ret sp (.len sp (.local sp 7 .sliceU8)))))) }

/-- A body that falls off its end, closed with `unreachable`. -/
def falloff : Core.Func :=
  { span := sp
    name := "falloff"
    params := [ { span := sp, id := 0, ty := .usize } ]
    ret := .usize
    body := .block sp (.skip sp) }

/-- The fixtures, in the order the checks use them. -/
def fixtures : List Core.Func :=
  [pz, widen, view, carry, preds, lits, scopes, join, slicecarry, retarm, indexing,
   subuse, falloff]

/-- Fail with a message naming the assertion unless the condition holds. -/
def check (what : String) (b : Bool) (detail : String) : IO Unit :=
  if b then pure () else throw (IO.userError s!"contract failure: {what}: {detail}")

/-- The lowered function, failing the run when lowering refuses the fixture. -/
def requireLowered (f : Core.Func) : IO Function :=
  match lower f with
  | .ok g => pure g
  | .error e => throw (IO.userError s!"contract failure: {f.name}: lower returned an error: {repr e}")

/-- The lowered function of a named fixture. -/
def loweredOf (pairs : List (Core.Func × Function)) (name : String) : Option Function :=
  (pairs.find? (fun p => p.1.name == name)).map (·.2)

/-- Every instruction of a function, in block order. -/
def instrsOf (f : Function) : List Instr :=
  f.blocks.flatMap (·.instrs)

/-- The blocks with an edge to `name`, one entry per edge. -/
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

/-- The phi instructions of a block: destination, result type, incoming edges. -/
def phisOf (b : Block) : List (String × Ty × List (String × Operand)) :=
  b.instrs.filterMap fun i =>
    match i with
    | .phi d ty inc => some (d, ty, inc)
    | _ => none

/-- The blocks that carry at least one phi. -/
def phiBlocks (f : Function) : List Block :=
  f.blocks.filter fun b => b.instrs.any Instr.isPhi

/-- The block carrying phis and not ending in `condbr`: a join. -/
def joinBlock? (f : Function) : Option Block :=
  (phiBlocks f).find? fun b =>
    match b.term with
    | .condbr .. => false
    | _ => true

/-- The block carrying phis and ending in `condbr`: a loop header. -/
def headerBlock? (f : Function) : Option Block :=
  (phiBlocks f).find? fun b =>
    match b.term with
    | .condbr .. => true
    | _ => false

/-- The conditional's two arm targets. -/
def condbrArms? (f : Function) : Option (String × String) :=
  f.blocks.findSome? fun b =>
    match b.term with
    | .condbr _ t e => some (t, e)
    | _ => none

/-- The incoming operand at a label. -/
def incomingAt (inc : List (String × Operand)) (label : String) : Option Operand :=
  (inc.find? (fun p => p.1 == label)).map (·.2)

/-- The labels of the incoming edges. -/
def incLabels (inc : List (String × Operand)) : List String := inc.map (·.1)

/-- An integer immediate operand. -/
def immAt (w : Nat) (v : Nat) : Operand := .imm (.int w (BitVec.ofNat w v))

/-- A register operand test. -/
def isReg (n : String) : Operand → Bool
  | .reg m => m == n
  | _ => false

/-- The register names among a list of operands, dropping immediates. -/
def regNames (xs : List Operand) : List String :=
  xs.filterMap fun o =>
    match o with
    | .reg n => some n
    | _ => none

/-- The `gep i8` parts: destination, base and index. -/
def gepParts : Instr → Option (String × Operand × Operand)
  | .gep d (.int 8) base idx => some (d, base, idx)
  | _ => none

/-- The `sub i64` parts: destination and the two operands. -/
def subParts : Instr → Option (String × Operand × Operand)
  | .binop d .sub 64 a b => some (d, a, b)
  | _ => none

/-- The `add` parts at a width. -/
def addParts (w : Nat) : Instr → Option (String × Operand × Operand)
  | .binop d .add w' a b => if w' == w then some (d, a, b) else none
  | _ => none

/-- The instruction at index `n`, if any. -/
def instrAt? (l : List Instr) (n : Nat) : Option Instr := (l.drop n).head?

/-- The `gep i8` parts at index `n`. -/
def gepAt (l : List Instr) (n : Nat) : Option (String × Operand × Operand) :=
  match instrAt? l n with
  | some i => gepParts i
  | none => none

/-- The `sub i64` parts at index `n`. -/
def subAt (l : List Instr) (n : Nat) : Option (String × Operand × Operand) :=
  match instrAt? l n with
  | some i => subParts i
  | none => none

/-- The first `gep i8` destination in a block. -/
def gepDestOf (l : List Instr) : Option String :=
  l.findSome? fun i =>
    match gepParts i with
    | some p => some p.1
    | none => none

/-- The first `sub i64` destination in a block. -/
def subDestOf (l : List Instr) : Option String :=
  l.findSome? fun i =>
    match subParts i with
    | some p => some p.1
    | none => none

/-- The first `add` destination at a width in a block. -/
def addDestOf (w : Nat) (l : List Instr) : Option String :=
  l.findSome? fun i =>
    match addParts w i with
    | some p => some p.1
    | none => none

/-- Every phi names each predecessor exactly once, and its incoming labels are
exactly its block's predecessor edges, recomputed from the same function. -/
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

/-- The instruction fragment the lowering emits. -/
def admittedInstr : Instr → Bool
  | .binop _ op _ _ _ => decide (op = .add) || decide (op = .sub)
  | .icmp _ p _ _ _ => admittedPred p
  | .zext .. => true
  | .load _ (.int 8) _ => true
  | .store (.int 8) _ _ => true
  | .gep _ (.int 8) _ _ => true
  | .phi .. => true
  | _ => false

/-- The terminator fragment the lowering emits. -/
def admittedTerm : Term → Bool
  | .ret .. => true
  | .br .. => true
  | .condbr .. => true
  | .unreachable => true

/-- The parameter list the private ABI gives a core parameter list: `%p<id>` for
a scalar, and `%p<id>` with `%p<id>_len` typed `(ptr, i64)` for a slice. -/
def abiParams : List Core.Param → List (String × Ty)
  | [] => []
  | p :: rest =>
      let r := "%p" ++ toString p.id
      let l := r ++ "_len"
      (match p.ty with
       | .bool => [(r, .int 1)]
       | .u8 => [(r, .int 8)]
       | .u32 => [(r, .int 32)]
       | .u64 => [(r, .int 64)]
       | .usize => [(r, .int 64)]
       | .sliceConstU8 => [(r, .ptr), (l, .int 64)]
       | .sliceU8 => [(r, .ptr), (l, .int 64)]
       | .manyPtr _ _ | .ptr _ _ => [(r, .ptr)]) ++ abiParams rest

/-- Every `ret` is at the lowered function's return type. -/
def retOk (f : Function) : Bool :=
  f.blocks.all fun b =>
    match b.term with
    | .ret ty _ => ty == f.retTy
    | _ => true

/-- The function returns somewhere. -/
def hasRet (f : Function) : Bool :=
  f.blocks.any fun b =>
    match b.term with
    | .ret .. => true
    | _ => false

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

/-- An integer comparison at one predicate and width. -/
def isIcmp (p : IPred) (w : Nat) : Instr → Bool
  | .icmp _ q w' _ _ => q == p && w' == w
  | _ => false

/-- A binary operation at one operator and width. -/
def isBinop (op : BinOp) (w : Nat) : Instr → Bool
  | .binop _ op' w' _ _ => op' == op && w' == w
  | _ => false

/-- A `load` or `store` of a byte, immediately after the `i8` GEP that supplies
its address: the GEP's destination is the access's pointer operand. -/
def accessPair : Instr → Instr → Bool
  | .gep d (.int 8) _ _, .load _ (.int 8) (.reg p) => d == p
  | .gep d (.int 8) _ _, .store (.int 8) _ (.reg p) => d == p
  | _, .load _ (.int 8) _ => false
  | _, .store (.int 8) _ _ => false
  | _, _ => true

/-- Every byte access in the function is preceded by the `i8` GEP that supplies
its address, and a block never begins or ends with one. -/
def accessesOk (f : Function) : Bool :=
  f.blocks.all fun b =>
    let rec go : List Instr → Bool
      | [] => true
      | [i] => !(isLoad8 i) && !(isStore8 i)
      | i :: j :: rest => accessPair i j && go (j :: rest)
    go b.instrs

/-- A loop header: it branches on a condition, it carries phis, and it has
exactly two incoming edges (the preheader and the latch). -/
def headerOk (f : Function) : Bool :=
  f.blocks.any fun h =>
    (match h.term with
     | .condbr .. => true
     | _ => false) &&
    h.instrs.any (fun i => i.isPhi) &&
    (blockPreds f h.name).length == 2

/-- A two-armed join: a block with phis and two predecessors, each predecessor
an arm branching to it from the conditional. -/
def joinOk (f : Function) : Bool :=
  f.blocks.any fun j =>
    j.instrs.any (fun i => i.isPhi) &&
    (blockPreds f j.name).length == 2 &&
    f.blocks.any fun c =>
      match c.term with
      | .condbr _ t e =>
          (match f.findBlock t, f.findBlock e with
           | some bt, some be =>
               (match bt.term, be.term with
                | .br d1, .br d2 => d1 == j.name && d2 == j.name
                | _, _ => false)
           | _, _ => false)
      | _ => false

/-- Every conditional branches on an `i1` value: a one-bit literal, or a
register the function defines at `i1`. -/
def condI1Ok (f : Function) : Bool :=
  f.blocks.all fun b =>
    match b.term with
    | .condbr c _ _ =>
        match c with
        | .imm (.int 1 _) => true
        | .reg r => f.regType r == some (.int 1)
        | _ => false
    | _ => true

/-- A substring test: the needle occurs when splitting on it yields more than
one piece. -/
def mentions (needle haystack : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Every phi of the block labels exactly the block's recomputed predecessor
edges, once per edge and with no repeat. -/
def labelsMatchPreds (f : Function) (b : Block)
    (inc : List (String × Operand)) : Bool :=
  inc.length == 2 &&
  (incLabels inc).eraseDups.length == 2 &&
  sameMultiset (incLabels inc) (blockPreds f b.name)

/-- Run every assertion against the fixtures and the module they lower to, then
print the module text. -/
def runContract : IO Unit := do
  for f in fixtures do
    check s!"{f.name}: the fixture is admitted core" f.wf "Func.wf = false"
  let pairs ← fixtures.mapM fun f => do
    let lf ← requireLowered f
    pure (f, lf)
  for (f, lf) in pairs do
    check s!"{f.name}: Function.wf" lf.wf "the lowered function is not well formed"
    check s!"{f.name}: parameter ABI"
      (decide (lf.params = abiParams f.params))
      s!"parameters {repr lf.params}"
    check s!"{f.name}: admitted instruction fragment"
      ((instrsOf lf).all admittedInstr)
      "an instruction outside the admitted fragment was emitted"
    check s!"{f.name}: admitted terminator"
      (lf.blocks.all (fun b => admittedTerm b.term))
      "a terminator outside the admitted fragment was emitted"
    check s!"{f.name}: phi edges"
      (phiOk lf)
      "a phi's incoming labels are not its block's predecessor edges, or a label repeats"
    check s!"{f.name}: return type"
      (retOk lf && (f.name == "falloff" || hasRet lf))
      "a ret's type is not the lowered function's return type, or no ret exists"
    check s!"{f.name}: byte access shape"
      (accessesOk lf)
      "a byte load or store is not preceded by the i8 GEP that supplies its address"

  let some pzLf := loweredOf pairs "pz"
    | throw (IO.userError "contract failure: pz: not lowered")
  let pzInstrs := instrsOf pzLf
  check "pz: loop header carries phis from two predecessors"
    (headerOk pzLf)
    "no conditional header with phis from exactly two predecessors"
  check "pz: the return is i64" (pzLf.retTy == .int 64) s!"return type {repr pzLf.retTy}"
  check "pz: a byte GEP, a byte load and a byte store are emitted"
    (pzInstrs.any isGep8 && pzInstrs.any isLoad8 && pzInstrs.any isStore8)
    "a byte GEP, load or store is missing"
  check "pz: the loop condition is an unsigned i64 comparison"
    (pzInstrs.any (isIcmp .ult 64))
    "no icmp ult i64"
  check "pz: the copy condition is an i8 inequality"
    (pzInstrs.any (isIcmp .ne 8))
    "no icmp ne i8"
  check "pz: the counter arithmetic is an i64 addition"
    (pzInstrs.any (isBinop .add 64))
    "no add i64"

  let some pzHeader := headerBlock? pzLf
    | throw (IO.userError "contract failure: pz: no phi-carrying block ending in condbr")
  let pzHPhis := phisOf pzHeader
  check "pz: the loop header carries exactly two i64 phis"
    (pzHPhis.length == 2 && pzHPhis.all (fun p => p.2.1 == Ty.int 64))
    s!"header phis {repr pzHPhis}"
  check "pz: each header phi labels exactly the header's predecessors, once per edge"
    (pzHPhis.all fun p => labelsMatchPreds pzLf pzHeader p.2.2)
    "a header phi's incoming labels are not the header's two predecessor edges"
  check "pz: the loop condition is evaluated in the header on a carried value and the source length"
    (match pzHeader.term with
     | .condbr (.reg r) _ _ =>
         pzHeader.instrs.any fun i =>
           match i with
           | .icmp d .ult 64 (.reg a) (.reg b) =>
               d == r && b == "%p0_len" && pzHPhis.any (fun p => p.1 == a)
           | _ => false
     | _ => false)
    "the header's icmp ult i64 does not compare a header phi with %p0_len, or the condbr does not branch on it"
  let some pzJoin := joinBlock? pzLf
    | throw (IO.userError "contract failure: pz: no conditional join block")
  let pzJPhis := phisOf pzJoin
  let pzRecJoin := match pzJPhis with | [(d, _, _)] => some d | _ => none
  let pzRecAdd := addDestOf 64 pzJoin.instrs
  check "pz: the header's two latch operands are the join's copied index and the outer add"
    (match pzRecJoin, pzRecAdd, pzHPhis with
     | some jd, some ad, [p1, p2] =>
         (match incomingAt p1.2.2 pzJoin.name, incomingAt p2.2.2 pzJoin.name with
          | some a, some b =>
              let names := regNames [a, b]
              names.length == 2 && sameMultiset names [jd, ad]
          | _, _ => false)
     | _, _, _ => false)
    "the latch operands are not the join's phi destination and the body's outer add destination"

  let some widenLf := loweredOf pairs "widen"
    | throw (IO.userError "contract failure: widen: not lowered")
  let widenInstrs := instrsOf widenLf
  let zexts := widenInstrs.filterMap fun i =>
    match i with
    | .zext _ a b _ => some (a, b)
    | _ => none
  check "widen: the return is i64" (widenLf.retTy == .int 64) s!"return type {repr widenLf.retTy}"
  check "widen: every widening conversion is a zero extension at its widths"
    (widenInstrs.length == 5 &&
     widenInstrs.all (fun i => match i with | .zext .. => true | _ => false) &&
     decide (zexts = [(8, 32), (8, 64), (8, 64), (32, 64), (32, 64)]))
    s!"extensions {repr zexts}"

  let some viewLf := loweredOf pairs "view"
    | throw (IO.userError "contract failure: view: not lowered")
  let viewInstrs := instrsOf viewLf
  check "view: the return is i64" (viewLf.retTy == .int 64) s!"return type {repr viewLf.retTy}"
  check "view: a subslice is one GEP i8 and one SUB i64"
    (match viewInstrs with
     | [.gep _ (.int 8) _ _, .binop _ .sub 64 _ _] => true
     | _ => false)
    s!"instructions {repr viewInstrs}"

  let some carryLf := loweredOf pairs "carry"
    | throw (IO.userError "contract failure: carry: not lowered")
  let carryOps := (instrsOf carryLf).filterMap fun i =>
    match i with
    | .binop _ op w _ _ => some (op, w)
    | _ => none
  check "carry: the return is i64" (carryLf.retTy == .int 64) s!"return type {repr carryLf.retTy}"
  check "carry: arithmetic is plain add and sub at the operand widths"
    (decide (carryOps = [(.add, 32), (.sub, 64), (.add, 32), (.add, 64)]))
    s!"binary operations {repr carryOps}"
  check "carry: the widening conversion is a zero extension"
    ((instrsOf carryLf).any (fun i => match i with | .zext _ 32 64 _ => true | _ => false))
    "no zext i32 to i64"

  let some predsLf := loweredOf pairs "preds"
    | throw (IO.userError "contract failure: preds: not lowered")
  let predList := (instrsOf predsLf).filterMap fun i =>
    match i with
    | .icmp _ p w _ _ => some (p, w)
    | _ => none
  check "preds: the return is i1" (predsLf.retTy == .int 1) s!"return type {repr predsLf.retTy}"
  check "preds: the six predicates at i32, in order"
    (decide (predList = [(.eq, 32), (.ne, 32), (.ult, 32), (.ule, 32), (.ugt, 32), (.uge, 32)]))
    s!"comparisons {repr predList}"

  let some litsLf := loweredOf pairs "lits"
    | throw (IO.userError "contract failure: lits: not lowered")
  let returning := litsLf.blocks.filter fun b =>
    match b.term with
    | .ret .. => true
    | _ => false
  check "lits: the return is i64" (litsLf.retTy == .int 64) s!"return type {repr litsLf.retTy}"
  check "lits: both arms return" (returning.length == 2) s!"{returning.length} returning blocks"
  check "lits: every ret is at the return type" (retOk litsLf)
    "a ret type differs from the lowered function's return type"
  check "lits: every conditional branches on an i1 value" (condI1Ok litsLf)
    "a condbr condition is not an i1 value"
  check "lits: the u64 literal lowers as an i64 immediate"
    (litsLf.blocks.any fun b =>
      match b.term with
      | .ret (.int 64) (some (.imm (.int 64 v))) => v.toNat == 18446744073709551615
      | _ => false)
    "no ret carries the u64 literal as an i64 immediate"

  let some scopesLf := loweredOf pairs "scopes"
    | throw (IO.userError "contract failure: scopes: not lowered")
  check "scopes: block and skip emit nothing"
    (scopesLf.blocks.length == 1 && scopesLf.blocks.all (fun b => b.instrs.isEmpty))
    s!"{scopesLf.blocks.length} blocks"
  check "scopes: the single block returns a value"
    (scopesLf.blocks.all fun b =>
      match b.term with
      | .ret _ (some _) => true
      | _ => false)
    "the block does not return a value"

  let some joinLf := loweredOf pairs "join"
    | throw (IO.userError "contract failure: join: not lowered")
  check "join: the return is i64" (joinLf.retTy == .int 64) s!"return type {repr joinLf.retTy}"
  check "join: both arms reach a join that carries phis"
    (joinOk joinLf)
    "no join block with phis and two arm predecessors"
  let some joinBlk := joinBlock? joinLf
    | throw (IO.userError "contract failure: join: no phi-carrying join block")
  let joinPhis := phisOf joinBlk
  check "join: the join carries exactly one i64 phi"
    (match joinPhis with
     | [(_, .int 64, _)] => true
     | _ => false)
    s!"join phis {repr joinPhis}"
  let some (joinTo, joinElse) := condbrArms? joinLf
    | throw (IO.userError "contract failure: join: no conditional")
  check "join: the phi labels exactly the conditional's two arms"
    (joinPhis.all fun p => labelsMatchPreds joinLf joinBlk p.2.2 &&
      sameMultiset (incLabels p.2.2) [joinTo, joinElse])
    "the join phi's labels are not the conditional's two arm blocks"
  check "join: the then edge carries 1 and the else edge carries 2"
    (match joinPhis with
     | [(_, _, inc)] => incomingAt inc joinTo == some (immAt 64 1) &&
                        incomingAt inc joinElse == some (immAt 64 2)
     | _ => false)
    "a join-phi incoming operand is not the arm's immediate"

  let some scLf := loweredOf pairs "slicecarry"
    | throw (IO.userError "contract failure: slicecarry: not lowered")
  let some scJoin := joinBlock? scLf
    | throw (IO.userError "contract failure: slicecarry: no conditional join block")
  let scJPhis := phisOf scJoin
  check "slicecarry: the conditional join carries a ptr phi then an i64 phi"
    (match scJPhis with
     | [(_, .ptr, _), (_, .int 64, _)] => true
     | _ => false)
    s!"join phis {repr scJPhis}"
  check "slicecarry: each join phi labels exactly the two arm predecessors"
    (scJPhis.all fun p => labelsMatchPreds scLf scJoin p.2.2)
    "a join phi's incoming labels are not the join's two predecessor edges"
  let some (scThen, scElse) := condbrArms? scLf
    | throw (IO.userError "contract failure: slicecarry: no conditional")
  check "slicecarry: the join's labels are the conditional's two arms"
    (scJPhis.all fun p => sameMultiset (incLabels p.2.2) [scThen, scElse])
    "the join phi's labels are not the conditional's two arm blocks"
  check "slicecarry: each arm feeds the pointer phi from its GEP and the length phi from its SUB"
    (match scJPhis with
     | [(_, .ptr, ip), (_, .int 64, il)] =>
         [scThen, scElse].all fun lab =>
           match scLf.findBlock lab, incomingAt ip lab, incomingAt il lab with
           | some blk, some op, some ol =>
               (match gepDestOf blk.instrs with
                | some d => isReg d op
                | none => false) &&
               (match subDestOf blk.instrs with
                | some d => isReg d ol
                | none => false)
           | _, _, _ => false
     | _ => false)
    "an arm's phi operand is not its subslice GEP or SUB destination"
  let some scHeader := headerBlock? scLf
    | throw (IO.userError "contract failure: slicecarry: no phi-carrying header")
  let scHPhis := phisOf scHeader
  let scPtrPhis := scHPhis.filter (fun p => p.2.1 == Ty.ptr)
  let scIntPhis := scHPhis.filter (fun p => p.2.1 == Ty.int 64)
  check "slicecarry: the loop header holds one ptr phi and two i64 phis"
    (scHPhis.length == 3 && scPtrPhis.length == 1 && scIntPhis.length == 2)
    s!"header phis {repr scHPhis}"
  check "slicecarry: each header phi labels exactly the header's two predecessors, once each"
    (scHPhis.all fun p => labelsMatchPreds scLf scHeader p.2.2)
    "a header phi's incoming labels are not the header's two predecessor edges"
  let some scPtrPhi := (match scPtrPhis with | [p] => some p | _ => none)
    | throw (IO.userError "contract failure: slicecarry: no single ptr header phi")
  let some (scJp, scJi) := (match scJPhis with
    | [(d1, _, _), (d2, _, _)] => some (d1, d2)
    | _ => none)
    | throw (IO.userError "contract failure: slicecarry: the join's phi destinations are missing")
  let scBodyBb := match scHeader.term with
    | .condbr _ t _ => t
    | _ => ""
  check "slicecarry: the loop header's predecessors are the join and the body"
    (let preds := blockPreds scLf scHeader.name
     preds.length == 2 && sameMultiset preds [scJoin.name, scBodyBb])
    "the header's predecessor edges are not the preheader and the body"
  let some scBody := scLf.findBlock scBodyBb
    | throw (IO.userError "contract failure: slicecarry: no body block")
  let scBodyGep := gepDestOf scBody.instrs
  let scBodySub := subDestOf scBody.instrs
  let scBodyAdd := addDestOf 64 scBody.instrs
  check "slicecarry: the slice-pair preheader operands are the join's ptr and i64 phis"
    (incomingAt scPtrPhi.2.2 scJoin.name == some (.reg scJp) &&
     (match scIntPhis.filter (fun p =>
        incomingAt p.2.2 scJoin.name == some (.reg scJi)) with
      | [_] => true
      | _ => false))
    "the slice pair's preheader operands are not the join's phi destinations"
  let some scLenPhi := (match scIntPhis.filter (fun p =>
      incomingAt p.2.2 scJoin.name == some (.reg scJi)) with
    | [p] => some p
    | _ => none)
    | throw (IO.userError "contract failure: slicecarry: no i64 header phi carries the join's length")
  let some scCountPhi := (match scIntPhis.filter (fun p =>
      incomingAt p.2.2 scJoin.name == some (immAt 64 0)) with
    | [p] => some p
    | _ => none)
    | throw (IO.userError "contract failure: slicecarry: no i64 header phi carries the zero counter")
  check "slicecarry: the slice pair's latch operands are the body's GEP and SUB"
    (incomingAt scPtrPhi.2.2 scBodyBb == scBodyGep.map (fun d => Operand.reg d) &&
     incomingAt scLenPhi.2.2 scBodyBb == scBodySub.map (fun d => Operand.reg d))
    "the slice pair's latch operands are not the body's subslice destinations"
  check "slicecarry: the counter's latch operand is the body's add i64"
    (incomingAt scCountPhi.2.2 scBodyBb == scBodyAdd.map (fun d => Operand.reg d))
    "the counter's latch operand is not the body's add i64 destination"
  check "slicecarry: the return after the loop is the slice pair's length phi"
    (let retOp := scLf.blocks.findSome? fun b =>
        match b.term with
        | .ret _ (some op) => some op
        | _ => none
     retOp == some (.reg scLenPhi.1))
    "the return operand is not the slice pair's i64 phi destination"

  let some raLf := loweredOf pairs "retarm"
    | throw (IO.userError "contract failure: retarm: not lowered")
  let some raJoin := joinBlock? raLf
    | throw (IO.userError "contract failure: retarm: no join block")
  let raPhis := phisOf raJoin
  check "retarm: the join carries exactly one i64 phi"
    (match raPhis with
     | [(_, .int 64, _)] => true
     | _ => false)
    s!"join phis {repr raPhis}"
  let some (raThen, raElse) := condbrArms? raLf
    | throw (IO.userError "contract failure: retarm: no conditional")
  let raPreds := blockPreds raLf raJoin.name
  check "retarm: the join's labels are exactly its recomputed predecessors"
    (raPhis.all fun p => labelsMatchPreds raLf raJoin p.2.2)
    "the join phi's incoming labels are not the join's two predecessor edges"
  let raFresh := raPreds.filter (fun l => l != raElse)
  check "retarm: the join's predecessors are the else arm and a fresh block, not the returning arm"
    (raPreds.length == 2 && raPreds.contains raElse &&
     raFresh.length == 1 && !raPreds.contains raThen && raFresh != [raThen])
    s!"join predecessors {repr raPreds}, then arm {raThen}, else arm {raElse}"
  check "retarm: both join predecessors reach it by br"
    (raPreds.all fun lab =>
      match raLf.findBlock lab with
      | some b => (match b.term with | .br d => d == raJoin.name | _ => false)
      | none => false)
    "a join predecessor does not end in a br to the join"
  check "retarm: the fresh edge carries 0 and the else arm's edge carries 5"
    (match raPhis, raFresh with
     | [(_, _, inc)], [fresh] =>
         incomingAt inc fresh == some (immAt 64 0) &&
         incomingAt inc raElse == some (immAt 64 5)
     | _, _ => false)
    "a join-phi incoming operand is not the expected immediate"
  check "retarm: the join returns its phi"
    (match raPhis, raJoin.term with
     | [(d, _, _)], .ret _ (some op) => op == .reg d
     | _, _ => false)
    "the join's ret operand is not its phi's destination"

  let some ixLf := loweredOf pairs "indexing"
    | throw (IO.userError "contract failure: indexing: not lowered")
  let ixInstrs := instrsOf ixLf
  check "indexing: the GEP before the load indexes with the i parameter over the slice base"
    (match gepAt ixInstrs 0, instrAt? ixInstrs 1 with
     | some (gd, base, idx), some (.load _ (.int 8) (.reg p)) =>
         gd == p && base == .reg "%p0" && idx == .reg "%p1"
     | _, _ => false)
    s!"instructions {repr ixInstrs}"
  check "indexing: the GEP before the store indexes with the j parameter over the slice base"
    (match gepAt ixInstrs 2, instrAt? ixInstrs 3 with
     | some (gd, base, idx), some (.store (.int 8) _ (.reg p)) =>
         gd == p && base == .reg "%p0" && idx == .reg "%p2"
     | _, _ => false)
    s!"instructions {repr ixInstrs}"
  check "indexing: the add i8 after the store takes the load's destination as its first operand"
    (match (instrAt? ixInstrs 1).bind (fun i =>
             match i with | .load d (.int 8) _ => some d | _ => none),
           (instrAt? ixInstrs 4).bind (fun i =>
             match i with | .binop _ .add 8 a _ => some a | _ => none) with
     | some ld, some a => a == .reg ld
     | _, _ => false)
    s!"instructions {repr ixInstrs}"

  let some suLf := loweredOf pairs "subuse"
    | throw (IO.userError "contract failure: subuse: not lowered")
  let suInstrs := instrsOf suLf
  let suGepDest := (gepAt suInstrs 0).map (fun p => p.1)
  check "subuse: the first GEP indexes with lo and its SUB subtracts lo from hi"
    (match gepAt suInstrs 0, subAt suInstrs 1 with
     | some (_, base, idx), some (_, hi, lo) =>
         base == .reg "%p0" && idx == .reg "%p1" &&
         hi == .reg "%p2" && lo == .reg "%p1"
     | _, _ => false)
    s!"instructions {repr suInstrs}"
  check "subuse: the store, the load and the nested subslice use the subslice's pointer"
    (match suGepDest, gepAt suInstrs 2, gepAt suInstrs 4, gepAt suInstrs 6 with
     | some d, some (_, b2, i2), some (_, b3, i3), some (_, b4, i4) =>
         b2 == .reg d && i2 == .reg "%p3" &&
         b3 == .reg d && i3 == immAt 64 0 &&
         b4 == .reg d && i4 == immAt 64 0
     | _, _, _, _ => false)
    s!"instructions {repr suInstrs}"
  check "subuse: the nested SUB takes hi2 then 0"
    (match subAt suInstrs 7 with
     | some (_, hi, lo) => hi == .reg "%p4" && lo == immAt 64 0
     | none => false)
    s!"instructions {repr suInstrs}"
  check "subuse: the return is the nested subslice's length"
    (match suGepDest, subAt suInstrs 7 with
     | some _, some (d, _, _) =>
         (match suLf.blocks.findSome? (fun b =>
            match b.term with | .ret _ (some op) => some op | _ => none) with
          | some op => op == .reg d
          | none => false)
     | _, _ => false)
    s!"instructions {repr suInstrs}"

  let some foLf := loweredOf pairs "falloff"
    | throw (IO.userError "contract failure: falloff: not lowered")
  check "falloff: the body is one block closed with unreachable"
    (foLf.blocks.length == 1 &&
     (match foLf.blocks with
      | [b] => (match b.term with | .unreachable => true | _ => false)
      | _ => false))
    s!"blocks {repr foLf.blocks}"
  check "falloff: no block terminates in ret"
    (foLf.blocks.all fun b =>
      match b.term with
      | .ret .. => false
      | _ => true)
    "a block terminates in ret"

  let m : Module := { decls := [], functions := pairs.map (·.2) }
  let text := Module.render m
  match parseModule text with
  | .error e =>
      throw (IO.userError s!"contract failure: round trip: the parser refused the printed module: {e}")
  | .ok m' =>
      check "round trip: the parsed module equals the lowered module"
        (decide (m' = m))
        "parseModule (Module.render m) differs from m"
      check "falloff: the parsed module keeps the unreachable terminator"
        (match m'.functions.find? (fun f => f.name == "falloff") with
         | some f => f.blocks.any fun b =>
             match b.term with
             | .unreachable => true
             | _ => false
         | none => false)
        "the parsed module has no falloff function closed with unreachable"
  check "tokens: the scanner finds its control token"
    (mentions "inbounds" "getelementptr inbounds")
    "the scanner did not find inbounds in the control string"
  for token in ["inbounds", "nsw", "nuw", "noalias", "tbaa"] do
    check s!"tokens: the printed module contains no '{token}'"
      (!(mentions token text))
      s!"the printed module contains '{token}'"
  IO.print text

end Zjson.Lowering.Emit.Contract

open Zjson.Lowering.Emit.Contract

/-- Check the lowering and print the module, or exit nonzero at the first
failed assertion. -/
def main : IO Unit := runContract
