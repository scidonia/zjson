/-
The fuel-indexed operational semantics of the admitted subset.

The semantics is a deterministic abstract machine. A configuration is
`State`: a local environment, a heap, the defer stack of the current block, and
the next free allocation identity (used only by address-of on a local scalar).
Expressions evaluate to a value and a state, or to a Zig error, a semantic
fault, or fuel exhaustion. Statements produce an `Exit`: normal completion,
return, error return, break, continue, fault, or exhaustion. Function calls run
a body from a fresh scope, and recursion is bounded by fuel.

`runTask` is a single structurally recursive function over fuel, with small
wrappers `eval`, `exec`, and `call` exposing the ledger's signatures. A
separate inductive relation is deliberately not introduced: the function is the
definition, and its determinism is by construction.

Exit discipline:
* `try e` unwraps a success and propagates a Zig error to the enclosing
  function (`Exit.errored`); `catch` and `orelse` handle the error or absence
  in the expression.
* A `block` runs its own defers on every Zig exit, last-in-first-out:
  `defer` on normal, return, break, continue, and error exits; `errdefer` only
  on an error exit. A semantic fault is an abort, not a Zig error, so no defer
  runs on a fault.
* `while` consumes `break` as normal completion and `continue` (plus the
  continue expression) as the next iteration.
* `for (slice) |x| body` walks the slice elements in order, binding `x` as an
  immutable local per element; `break` ends the loop and `continue` advances to
  the next element.
* `inline for` is the comptime-unrolled loop; its body runs with the index bound
  as `usize`.
* `@atomicLoad`/`@atomicStore` perform a checked single-pointer heap access at a
  modeled scalar width with a validated memory-order tag. The machine is
  sequential, so acquire/release are ordering annotations on the ordered load or
  store; cross-thread synchronization is not represented by this semantics.

The extern oracle is an ordinary function parameter. It never adds an axiom;
`ExternOracle.never` makes every extern call an `unmodeledExtern` fault.
-/

import Zjson.Semantics.Model.Basic
import Zjson.Theory.ZigSubset.Syntax
import Zjson.Theory.ZigSubset.Values
import Zjson.Theory.ZigSubset.Memory

namespace Zjson.Theory.ZigSubset

open Zjson.Core (SliceDesc PtrDesc)
open Zjson.Semantics.Model

/-! ## State, faults, and the extern boundary -/

/-- A registered defer: whether it is an `errdefer`, and its body. -/
structure Defer where
  isErr : Bool
  body : Stmt

/-- The current configuration: locals, heap, the current block's defer stack,
and the next allocation identity for address-of on a scalar local. -/
structure State where
  env       : Env
  heap      : Heap
  defers    : List Defer
  nextAlloc : Nat

/-- A semantic fault. These are not Zig errors: they are the verification
semantics' report that the program left the admitted domain. -/
inductive SemFault where
  | mem (f : MemFault)
  | unsupportedLayout
  | overlap
  | lengthMismatch
  | overflow
  | underflow
  | unsupportedSignedArith
  | nullUnwrap
  | undefinedValue
  | unboundLocal (x : LocalId)
  | constAssign (x : LocalId)
  | typeMismatch
  | badField (name : String)
  | badEnum (name : String)
  | noMatch
  | missingFunction (name : Nat)
  | missingExport (name : String)
  | arityMismatch
  | unmodeledExtern (name : Nat)
  | unmodeledComptime (name : String)
  | noReturn
  | unsupported
deriving Repr, DecidableEq

/-- The extern/C ABI boundary. A call returns a value and a new heap, a Zig
error, or `none` for an unmodeled call. The oracle is a total function; it is
the explicit external assumption Z0 does not discharge. -/
structure ExternOracle where
  call : Nat → List Val → Heap → Option (Except Nat (Val × Heap))

/-- The oracle that models no extern call. -/
def ExternOracle.never : ExternOracle := ⟨fun _ _ _ => none⟩

/-- The result of evaluating an expression. -/
inductive EvalRes where
  | ok (v : Val) (st : State)
  | err (e : Nat) (st : State)
  | fault (f : SemFault)
  | exhausted

/-- The result of evaluating an argument list. -/
inductive EvalArgsRes where
  | ok (vs : List Val) (st : State)
  | err (e : Nat) (st : State)
  | fault (f : SemFault)
  | exhausted

/-- The result of a function call. -/
inductive RunRes where
  | ok (v : Val) (st : State)
  | err (e : Nat) (st : State)
  | fault (f : SemFault)
  | exhausted

/-- The exit of a statement. -/
inductive Exit where
  | normal (st : State)
  | returned (v : Val) (st : State)
  | errored (e : Nat) (st : State)
  | broke (st : State)
  | continued (st : State)
  | faulted (f : SemFault)
  | exhausted

/-! ## Task machine -/

/-- A unit of work for the fuel-indexed machine. `inlineFor` and `sliceFor`
carry their index so a loop is not restarted by re-entering the statement. -/
inductive Task where
  | expr (st : State) (e : Expr)
  | args (st : State) (es : List Expr)
  | stmt (st : State) (s : Stmt)
  | call (fid : Nat) (args : List Val) (st : State)
  | defers (st : State) (onError : Bool) (ds : List Defer)
  | loop (st : State) (cond : Expr) (cont : Option Expr) (body : Stmt)
  | inlineFor (st : State) (k n : Nat) (x : LocalId) (body : Stmt)
  | sliceFor (st : State) (d : SliceDesc) (elem : Ty) (k n : Nat) (x : LocalId) (body : Stmt)

/-- The machine's result, tagged by the task kind. -/
inductive TaskRes where
  | ev (r : EvalRes)
  | evArgs (r : EvalArgsRes)
  | ex (r : Exit)
  | run (r : RunRes)
  | defs (r : Except SemFault State)
  | exhausted

namespace TaskRes

def asEval : TaskRes → EvalRes
  | .ev r => r
  | _ => .exhausted

def asArgs : TaskRes → EvalArgsRes
  | .evArgs r => r
  | _ => .exhausted

def asExit : TaskRes → Exit
  | .ex r => r
  | _ => .exhausted

def asRun : TaskRes → RunRes
  | .run r => r
  | _ => .exhausted

def asDefs : TaskRes → Except SemFault State
  | .defs r => r
  | _ => .error .unsupported

end TaskRes

/-- Continue a successful expression evaluation. An error or fault stays in
`EvalRes`; the enclosing statement lifts it to an exit. -/
def evalThen (r : TaskRes) (k : Val → State → TaskRes) : TaskRes :=
  match r.asEval with
  | .ok v st => k v st
  | .err e st => .ev (.err e st)
  | .fault f => .ev (.fault f)
  | .exhausted => .exhausted

/-- Statement-level expression continuation: a Zig error becomes an error
return and a fault becomes a faulted exit. -/
def evalThenExit (r : TaskRes) (k : State → TaskRes) : TaskRes :=
  match r.asEval with
  | .ok _ st => k st
  | .err e st => .ex (.errored e st)
  | .fault f => .ex (.faulted f)
  | .exhausted => .exhausted

/-- Statement-level expression continuation that keeps the value. -/
def evalThenExitVal (r : TaskRes) (k : Val → State → TaskRes) : TaskRes :=
  match r.asEval with
  | .ok v st => k v st
  | .err e st => .ex (.errored e st)
  | .fault f => .ex (.faulted f)
  | .exhausted => .exhausted

/-- Continue a successful argument-list evaluation. -/
def argsThen (r : TaskRes) (k : List Val → State → TaskRes) : TaskRes :=
  match r.asArgs with
  | .ok vs st => k vs st
  | .err e st => .evArgs (.err e st)
  | .fault f => .evArgs (.fault f)
  | .exhausted => .exhausted

/-- Continue a normal statement exit. -/
def execThen (r : TaskRes) (k : State → TaskRes) : TaskRes :=
  match r.asExit with
  | .normal st => k st
  | e => .ex e

/-- Map a checked access to a semantic fault. -/
def liftAccess : AccessFault → SemFault
  | .mem f => .mem f
  | .unsupportedLayout => .unsupportedLayout
  | .overlap => .overlap
  | .lengthMismatch => .lengthMismatch

/-- Lift an `Except AccessFault` into `Except SemFault`. -/
def liftAccessExcept {α : Type} : Except AccessFault α → Except SemFault α
  | .ok x => .ok x
  | .error f => .error (liftAccess f)

/-- Slice a fixed-array field of a struct through a single-item pointer,
checking the field declaration, the layout slot, the result slice type, the
descriptor's `usize` range, and the element bounds. Open ranges use the full
array length as the upper bound. -/
def evalFieldSlice (p : Program) (d : PtrDesc) (elemTy : Ty)
    (field : String) (resTy : Ty) (lo : Nat) (hi? : Option Nat) :
    Except SemFault Val :=
  match elemTy with
  | .strct sn _ fts =>
      match lookupPair? fts field, p.layout.lookup sn with
      | some (.array n elem), some entry =>
          match lookupPair? entry.offsets field, elem.byteSize? with
          | some off, some sz =>
              if !(resTy == Ty.slice (decide d.isConst) elem) ||
                 !(decide (off + n * sz ≤ entry.size)) then
                .error .unsupportedLayout
              else if decide (d.offset + off + n * sz > SliceDesc.maxUsize) then
                .error .overflow
              else
                let hi := hi?.getD n
                if hi < lo ∨ n < hi then .error (.mem .outOfBounds)
                else .ok (Val.slice
                  ⟨d.alloc, d.offset + off + lo * sz, (hi - lo) * sz,
                    if d.isConst then .readOnly else .writable⟩ elem)
          | _, _ => .error .unsupportedLayout
      | _, _ => .error .unsupportedLayout
  | _ => .error .typeMismatch


/-! ## Value operations -/

/-- Pointwise map over two equal-length lane lists. -/
def vectorLaneMap2 (f : Val → Val → Option Val)
    (xs ys : List Val) : Option (List Val) :=
  if xs.length = ys.length then
    (xs.zip ys).mapM (fun p => f p.1 p.2)
  else none

/-- Compare two scalar lanes under a numeric comparison operator. -/
def vectorCmpLane (op : BinOp) (x y : Val) : Option Val :=
  match x.asNat?, y.asNat? with
  | some m, some n =>
      some (.scalar (.bool
        (match op with
         | .lt => decide (m < n)
         | .le => decide (m ≤ n)
         | .gt => decide (n < m)
         | _ => decide (n ≤ m))))
  | _, _ => none

/-- Apply a bitwise operator to two same-typed lanes: boolean lanes use
boolean and/or/xor, unsigned lanes of equal width use the natural bitwise
operations. -/
def vectorBitLane (op : BinOp) (x y : Val) : Option Val :=
  match x, y with
  | .scalar (.bool a), .scalar (.bool b) =>
      match op with
      | .bitAnd => some (.scalar (.bool (a && b)))
      | .bitOr => some (.scalar (.bool (a || b)))
      | .bitXor => some (.scalar (.bool (a != b)))
      | _ => none
  | .scalar (.int false w a), .scalar (.int false w' b) =>
      if w ≠ w' then none
      else
        match op with
        | .bitAnd => some (.scalar (.int false w (a &&& b)))
        | .bitOr => some (.scalar (.int false w (a ||| b)))
        | .bitXor => some (.scalar (.int false w (a ^^^ b)))
        | _ => none
  | _, _ => none

/-- Accumulate a list of boolean scalar lanes into a natural bit pattern,
starting at bit index `i`: lane `i` contributes `2 ^ i` when true. -/
def vectorBoolNatAux (i : Nat) : List Val → Option Nat
  | [] => some 0
  | .scalar (.bool b) :: rest =>
      match vectorBoolNatAux (i + 1) rest with
      | some m => some (if b then 2 ^ i + m else m)
      | none => none
  | _ :: _ => none

/-- Convert a list of boolean scalar lanes to a natural bit pattern with lane
0 as bit 0. -/
def vectorBoolNat (xs : List Val) : Option Nat := vectorBoolNatAux 0 xs

/-- Fold the unsigned lanes of a width-`w` vector with bitwise OR, in lane
order. Every lane must be a scalar unsigned integer of width `w` and below
`2^w`; the empty vector reduces to `0`. -/
def vectorOrNat (w : Nat) : List Val → Option Nat
  | [] => some 0
  | .scalar (.int false w' n) :: rest =>
      if w' = w ∧ n < 2 ^ w then
        match vectorOrNat w rest with
        | some m => some (n ||| m)
        | none => none
      else none
  | _ :: _ => none

/-- Apply a binary operator to two values. Unsigned arithmetic faults on
overflow/underflow; `+%`, `-%` and `*%` wrap. Signed arithmetic is outside the
executable subset and is named `unsupportedSignedArith`. Vector comparisons
and bitwise operations act lane-wise. -/
def evalBin (op : BinOp) (a b : Val) : Except SemFault Val :=
  match op with
  | .eq =>
      match a, b with
      | .vector e1 xs, .vector e2 ys =>
          if (e1 == e2) && decide (xs.length = ys.length) then
            .ok (.vector .bool
              ((xs.zip ys).map (fun p => .scalar (.bool (p.1 == p.2)))))
          else .error .typeMismatch
      | _, _ => .ok (.scalar (.bool (a == b)))
  | .ne =>
      match a, b with
      | .vector e1 xs, .vector e2 ys =>
          if (e1 == e2) && decide (xs.length = ys.length) then
            .ok (.vector .bool
              ((xs.zip ys).map (fun p => .scalar (.bool (p.1 != p.2)))))
          else .error .typeMismatch
      | _, _ => .ok (.scalar (.bool (a != b)))
  | .and =>
      match a.asBool?, b.asBool? with
      | some x, some y => .ok (.scalar (.bool (x && y)))
      | _, _ => .error .typeMismatch
  | .or =>
      match a.asBool?, b.asBool? with
      | some x, some y => .ok (.scalar (.bool (x || y)))
      | _, _ => .error .typeMismatch
  | .lt | .le | .gt | .ge =>
      match a, b with
      | .vector _ xs, .vector _ ys =>
          match vectorLaneMap2 (vectorCmpLane op) xs ys with
          | some zs => .ok (.vector .bool zs)
          | none => .error .typeMismatch
      | _, _ =>
          match a.asNat?, b.asNat? with
          | some m, some n =>
              .ok (.scalar (.bool
                (match op with
                 | .lt => decide (m < n)
                 | .le => decide (m ≤ n)
                 | .gt => decide (n < m)
                 | _ => decide (n ≤ m))))
          | _, _ => .error .typeMismatch
  | .bitAnd | .bitOr | .bitXor =>
      match a, b with
      | .vector e xs, .vector e' ys =>
          if e == e' then
            match vectorLaneMap2 (vectorBitLane op) xs ys with
            | some zs => .ok (.vector e zs)
            | none => .error .typeMismatch
          else .error .typeMismatch
      | _, _ =>
          match a.ty?, b.ty?, a.asNat?, b.asNat? with
          | some (.int s w), some (.int s' w'), some m, some n =>
              if s || s' || decide (w ≠ w') then .error .unsupportedSignedArith
              else
                match op with
                | .bitAnd => .ok (.scalar (.int false w (m &&& n)))
                | .bitOr => .ok (.scalar (.int false w (m ||| n)))
                | .bitXor => .ok (.scalar (.int false w (m ^^^ n)))
                | _ => .error .unsupported
          | _, _, _, _ => .error .typeMismatch
  | .shl | .shr =>
      match a.ty?, b.ty?, a.asNat?, b.asNat? with
      | some (.int false w), some (.int false _), some m, some n =>
          match op with
          | .shl =>
              if n < w then
                .ok (.scalar (.int false w ((m * 2 ^ n) % (2 ^ w))))
              else .error .overflow
          | .shr =>
              if n < w then .ok (.scalar (.int false w (m / 2 ^ n)))
              else .error .overflow
          | _ => .error .unsupported
      | some (.int true _), _, _, _ => .error .unsupportedSignedArith
      | _, _, _, _ => .error .typeMismatch
  | .add =>
      match a, b with
      | .manyPtr d e, .scalar (.int false _ n) =>
          if e.elemAddOK then
            match e.byteSize? with
            | some sz =>
                if sz = d.elem.bytes then
                  match PtrOps.add? d n with
                  | some d' => .ok (.manyPtr d' e)
                  | none => .error .overflow
                else .error .unsupportedLayout
            | none => .error .unsupportedLayout
          else .error .typeMismatch
      | .singlePtr d e, .scalar (.int false _ n) =>
          if e.elemAddOK then
            match e.byteSize? with
            | some sz =>
                if sz = d.elem.bytes then
                  match PtrOps.add? d n with
                  | some d' => .ok (.singlePtr d' e)
                  | none => .error .overflow
                else .error .unsupportedLayout
            | none => .error .unsupportedLayout
          else .error .typeMismatch
      | _, _ =>
          match a.ty?, b.ty?, a.asNat?, b.asNat? with
          | some (.int false w), some (.int false w'), some m, some n =>
              if decide (w ≠ w') then .error .unsupportedSignedArith
              else if m + n < 2 ^ w then
                match Val.ofIntAt? (.int false w) (m + n) with
                | some v => .ok v
                | none => .error .overflow
              else .error .overflow
          | some (.int true _), _, _, _ => .error .unsupportedSignedArith
          | some _, some (.int true _), _, _ => .error .unsupportedSignedArith
          | _, _, _, _ => .error .typeMismatch
  | .sub | .addWrap | .subWrap | .mul | .mulWrap =>
      match a.ty?, b.ty?, a.asNat?, b.asNat? with
      | some (.int s w), some (.int s' w'), some m, some n =>
          if s || s' || decide (w ≠ w') then .error .unsupportedSignedArith
          else
            let mod := 2 ^ w
            match op with
            | .sub =>
                if n ≤ m then
                  match Val.ofIntAt? (.int false w) (m - n) with
                  | some v => .ok v
                  | none => .error .underflow
                else .error .underflow
            | .addWrap =>
                match Val.ofIntAt? (.int false w) ((m + n) % mod) with
                | some v => .ok v
                | none => .error .overflow
            | .subWrap =>
                match Val.ofIntAt? (.int false w) ((m + mod - n) % mod) with
                | some v => .ok v
                | none => .error .overflow
            | .mul =>
                if m * n < mod then
                  match Val.ofIntAt? (.int false w) (m * n) with
                  | some v => .ok v
                  | none => .error .overflow
                else .error .overflow
            | _ =>
                match Val.ofIntAt? (.int false w) ((m * n) % mod) with
                | some v => .ok v
                | none => .error .overflow
      | _, _, _, _ => .error .typeMismatch

/-- Apply a unary operator. `-x` is two's-complement negation on a signed
integer; negating the most negative value faults. -/
def evalUn (op : UnOp) (a : Val) : Except SemFault Val :=
  match op with
  | .not =>
      match a.asBool? with
      | some x => .ok (.scalar (.bool (!x)))
      | none => .error .typeMismatch
  | .neg =>
      match a.ty?, a.asNat? with
      | some (.int true w), some n =>
          if n = 0 then .ok (.scalar (.int true w 0))
          else if n = 2 ^ (w - 1) then .error .overflow
          else
            match Val.ofIntAt? (.int true w) ((2 ^ w - n) % 2 ^ w) with
            | some v => .ok v
            | none => .error .overflow
      | _, _ => .error .typeMismatch
  | .bitNot =>
      match a.ty?, a.asNat? with
      | some (.int false w), some m =>
          .ok (.scalar (.int false w ((2 ^ w - 1) - m)))
      | some (.int true _), some _ => .error .unsupportedSignedArith
      | _, _ => .error .typeMismatch

/-- Apply an explicit cast. `ascribe` is the identity/widening/const coercion;
`intCast` checks the target range; `truncate` takes the low bits; `bitCast` reinterprets equal-size integer/`f64` representations, including a boolean
vector to an equal-width unsigned integer; `intFromPtr` converts a pointer
descriptor to its packed `usize` address; the pointer casts keep the
descriptor, update its element width and constness for the target pointer
type, and change the carried type. -/
def evalCast (k : CastKind) (to : Ty) (v : Val) : Except SemFault Val :=
  match k with
  | .ascribe =>
      match to, v with
      | .optional t, v' =>
          if v'.hasTy (.optional t) then .ok v'
          else if v'.hasTy t then .ok (.opt t (some v'))
          else .error .typeMismatch
      | .int s w, .scalar (.int s' w' n) =>
          if decide (s = s') && decide (w' ≤ w) && decide (n < 2 ^ w) then
            .ok (.scalar (.int s w n))
          else .error .typeMismatch
      | .slice true e, .slice d e' =>
          if e == e' then .ok (.slice { d with mode := .readOnly } e)
          else .error .typeMismatch
      | .ptr true e, .singlePtr d e' =>
          if e == e' then .ok (.singlePtr { d with isConst := true } e)
          else .error .typeMismatch
      | .manyPtr true e, .manyPtr d e' =>
          if e == e' then .ok (.manyPtr { d with isConst := true } e)
          else .error .typeMismatch
      | t, v => if v.hasTy t then .ok v else .error .typeMismatch
  | .intCast =>
      match to, v.asNat? with
      | .int s w, some n =>
          if n < 2 ^ w then
            match Val.ofIntAt? (.int s w) n with
            | some v => .ok v
            | none => .error .overflow
          else .error .overflow
      | _, _ => .error .typeMismatch
  | .truncate =>
      match to, v.asNat? with
      | .int s w, some n =>
          match Val.ofIntAt? (.int s w) (n % 2 ^ w) with
          | some v => .ok v
          | none => .error .typeMismatch
      | _, _ => .error .typeMismatch
  | .bitCast =>
      match to, v with
      | .int false w, .vector .bool xs =>
          if xs.length = w then
            match vectorBoolNat xs with
            | some m => .ok (.scalar (.int false w m))
            | none => .error .typeMismatch
          else .error .typeMismatch
      | .f64, .scalar (.int false 64 n) => .ok (.scalar (.f64 (UInt64.ofNat n)))
      | .int false 64, .scalar (.f64 bits) => .ok (.scalar (.int false 64 bits.toNat))
      | .int _ 64, .scalar (.int _ 64 n) => .ok (.scalar (.int false 64 n))
      | .int _ 32, .scalar (.int _ 32 n) => .ok (.scalar (.int false 32 n))
      | .f64, .scalar (.f64 bits) => .ok (.scalar (.f64 bits))
      | _, _ => .error .typeMismatch
  | .ptrCast =>
      let keepVector (c : Bool) (e : Ty) (d : PtrDesc) (many : Bool) :
          Except SemFault Val :=
    match e with
    | .vector _ (.int false 8) =>
      let d' : PtrDesc :=
        { alloc := d.alloc, offset := d.offset,
          elem := Zjson.Core.Ty.u8, isConst := c, many := many }
      .ok (if many then .manyPtr d' e else .singlePtr d' e)
    | _ => .error .typeMismatch
      match to, v with
      | .ptr c e, .singlePtr d _ =>
          match e.toCoreTy? with
          | some ce =>
              .ok (.singlePtr { d with elem := ce, isConst := c, many := false } e)
          | none => keepVector c e d false
      | .ptr c e, .manyPtr d _ =>
          match e.toCoreTy? with
          | some ce =>
              .ok (.singlePtr { d with elem := ce, isConst := c, many := false } e)
          | none => keepVector c e d false
      | .manyPtr c e, .manyPtr d _ =>
          match e.toCoreTy? with
          | some ce =>
              .ok (.manyPtr { d with elem := ce, isConst := c, many := true } e)
          | none => keepVector c e d true
      | .manyPtr c e, .singlePtr d _ =>
          match e.toCoreTy? with
          | some ce =>
              .ok (.manyPtr { d with elem := ce, isConst := c, many := true } e)
          | none => keepVector c e d true
      | _, _ => .error .typeMismatch
  | .intFromPtr =>
      match to, v with
      | .int false 64, .singlePtr d _ =>
          match PtrOps.ptrAddr? d with
          | some n => .ok (.scalar (.int false 64 n))
          | none => .error .overflow
      | .int false 64, .manyPtr d _ =>
          match PtrOps.ptrAddr? d with
          | some n => .ok (.scalar (.int false 64 n))
          | none => .error .overflow
      | _, _ => .error .typeMismatch
  | .alignCast => .ok v
  | .constCast =>
      match to, v with
      | .ptr _ e, .singlePtr d _ => .ok (.singlePtr { d with isConst := false } e)
      | .manyPtr _ e, .manyPtr d _ => .ok (.manyPtr { d with isConst := false } e)
      | _, _ => .error .typeMismatch

/-- Read element `i` from an array, slice, or pointer value. -/
def evalIndex (h : Heap) (base idx : Val) : Except SemFault Val :=
  match base, idx.asNat? with
  | .array _ elems, some i =>
      match elems[i]? with
      | some v => .ok v
      | none => .error (.mem .outOfBounds)
  | .slice d e, some i => liftAccessExcept (SliceOps.readElem? d e h i)
  | .manyPtr d e, some i => liftAccessExcept (PtrOps.readVal? d e h i)
  | .singlePtr d e, some 0 => liftAccessExcept (PtrOps.readVal? d e h 0)
  | .singlePtr _ _, some _ => .error (.mem .outOfBounds)
  | _, _ => .error .typeMismatch

/-- Write the leaf fields of a struct value into the heap at a pointer whose
byte offset already names the struct's first byte. Scalar fields are written
little-endian through the pin model and representable pointer-shaped fields
are packed; each field's offset comes from the supplied inner layout table. -/
def writeStructFields? (d : PtrDesc) (v : Val) (h : Heap)
    (fields : List (String × Ty)) (offsets : List (String × Nat))
    (size : Nat) : Except SemFault Heap :=
  match fields with
  | [] => .ok h
  | (fname, ft) :: rest =>
      match ft.toCoreTy?, ft.byteSize?, lookupPair? offsets fname, v.field? fname with
      | some core, some sz, some off, some fv =>
          if off + sz ≤ size then
            let fd : PtrDesc :=
              { alloc := d.alloc, offset := d.offset + off, elem := core,
                isConst := d.isConst, many := false }
            match liftAccessExcept (PtrOps.writeVal? fd ft h 0 fv) with
            | .ok h' => writeStructFields? d v h' rest offsets size
            | .error f => .error f
          else .error .unsupportedLayout
      | _, _, _, _ => .error .unsupportedLayout

/-- Store one field of a struct through a single-item pointer: a scalar field
through the pin model's checked little-endian byte store, a representable
pointer-shaped field by packed storage, or a one-level plain struct field by
writing its leaf fields at the outer and inner layout offsets. The field
offsets come from the program's aggregate layout table. -/
def storePtrField? (p : Program) (d : PtrDesc) (elemTy : Ty) (field : String)
    (v : Val) (h : Heap) : Except SemFault Heap :=
  match elemTy with
  | .strct name _ fts =>
      match lookupPair? fts field, p.layout.lookup name with
      | some fty, some entry =>
          match lookupPair? entry.offsets field with
          | some off =>
              match fty with
              | .strct fname _ ffs =>
                  match p.layout.lookup fname with
                  | some fentry =>
                      if off + fentry.size ≤ entry.size then
                        match v with
                        | .strct vt _ =>
                            if vt == fty then
                              let ds : PtrDesc :=
                                { alloc := d.alloc, offset := d.offset + off,
                                  elem := d.elem, isConst := d.isConst,
                                  many := false }
                              writeStructFields? ds v h ffs fentry.offsets
                                fentry.size
                            else .error .typeMismatch
                        | _ => .error .typeMismatch
                      else .error .unsupportedLayout
                  | none => .error .unsupportedLayout
              | _ =>
                  match fty.toCoreTy?, fty.byteSize? with
                  | some core, some sz =>
                      if off + sz ≤ entry.size then
                        let fd : PtrDesc :=
                          { alloc := d.alloc, offset := d.offset + off, elem := core,
                            isConst := d.isConst, many := false }
                        liftAccessExcept (PtrOps.writeVal? fd fty h 0 v)
                      else .error .unsupportedLayout
                  | _, _ => .error .unsupportedLayout
          | none => .error .unsupportedLayout
      | _, _ => .error .unsupportedLayout
  | _ => .error .typeMismatch

/-- Read one leaf field value at an absolute byte offset from the byte heap,
decoding scalar, pointer, and optional-pointer values. A nested struct field is
refused. -/
def readStructField? (p : Program) (d : PtrDesc) (h : Heap)
    (abs : Nat) (sz : Nat) (ft : Ty) : Except SemFault Val :=
  match ft with
  | .strct _ _ _ => .error .unsupportedLayout
  | _ =>
      match ft.toCoreTy?, ft.byteSize? with
      | some core, some fs =>
          if fs = sz then
            let fd : PtrDesc :=
              { alloc := d.alloc, offset := abs, elem := core,
                isConst := d.isConst, many := false }
            liftAccessExcept (PtrOps.readVal? fd ft h 0)
          else .error .unsupportedLayout
      | _, _ => .error .unsupportedLayout

/-- Read every leaf field of a one-level plain-struct field image from the
byte heap in declaration order. The recursion is structural on the field list,
so every sibling field uses the same depth and a struct of any field count is
read; nested struct fields are refused. -/
def readStructFields? (p : Program) (d : PtrDesc) (h : Heap)
    (size baseAbs : Nat) (ffs : List (String × Ty))
    (offsets : List (String × Nat)) : Except SemFault (List (String × Val)) :=
  match ffs with
  | [] => .ok []
  | (fn, ft) :: rest =>
      match lookupPair? offsets fn, fieldSlotSize? p.layout ft with
      | some sub, some sz =>
          if sub + sz ≤ size then
            match readStructField? p d h (baseAbs + sub) sz ft with
            | .error f => .error f
            | .ok v =>
                match readStructFields? p d h size baseAbs rest offsets with
                | .error f => .error f
                | .ok vs => .ok ((fn, v) :: vs)
          else .error .unsupportedLayout
      | _, _ => .error .unsupportedLayout

/-- Read one field of a struct through a single-item pointer: a scalar field
at its layout-table offset through the pin model's checked little-endian byte
read, a pointer-valued or optional-pointer field by decoding the packed
address stored in its 8-byte slot, and a plain-struct field by reading its
subfields at the inner layout offsets. -/
def readPtrField? (p : Program) (d : PtrDesc) (elemTy : Ty) (field : String)
    (h : Heap) : Except SemFault Val :=
  match elemTy with
  | .strct name _ fts =>
      match lookupPair? fts field, p.layout.lookup name with
      | some fty, some entry =>
          match lookupPair? entry.offsets field with
          | some off =>
              match fty with
              | .strct fname _ ffs =>
                  match p.layout.lookup fname with
                  | none => .error .unsupportedLayout
                  | some fentry =>
                      if off + fentry.size ≤ entry.size then
                        match readStructFields? p d h fentry.size
                            (d.offset + off) ffs fentry.offsets with
                        | .ok fs => .ok (.strct fty fs)
                        | .error f => .error f
                      else .error .unsupportedLayout
              | .bool | .int _ 8 | .int _ 32 | .int _ 64 | .f64 =>
                  match fty.toCoreTy?, fty.byteSize? with
                  | some core, some sz =>
                      if off + sz ≤ entry.size then
                        let fd : PtrDesc :=
                          { alloc := d.alloc, offset := d.offset + off, elem := core,
                            isConst := d.isConst, many := false }
                        liftAccessExcept (PtrOps.readVal? fd fty h 0)
                      else .error .unsupportedLayout
                  | _, _ => .error .unsupportedLayout
              | .ptr _ _ | .manyPtr _ _ | .optional _ =>
                  if ptrFieldOK fty then
                    match fty.toCoreTy?, fty.byteSize? with
                    | some core, some sz =>
                        if off + sz ≤ entry.size then
                          let fd : PtrDesc :=
                            { alloc := d.alloc, offset := d.offset + off, elem := core,
                              isConst := d.isConst, many := false }
                          liftAccessExcept (PtrOps.readVal? fd fty h 0)
                        else .error .unsupportedLayout
                    | _, _ => .error .unsupportedLayout
                  else .error .unsupportedLayout
              | _ => .error .unsupportedLayout
          | none => .error .unsupportedLayout
      | _, _ => .error .unsupportedLayout
  | _ => .error .typeMismatch

/-- Address a field of a plain struct through a mutable single-item pointer,
aliasing the receiver allocation at the field's supplied layout offset. No
allocation or byte copy is made; the receiver allocation id is preserved. -/
def addrOfField? (p : Program) (d : PtrDesc) (elemTy : Ty)
    (field : String) (fty : Ty) : Except SemFault Val :=
  match elemTy with
  | .strct sn isExtern fts =>
      if isExtern then .error .unsupportedLayout
      else
        match lookupPair? fts field, p.layout.lookup sn, fty.byteSize?,
            addrOfFieldCore? fty with
        | some dfty, some entry, some sz, some core =>
            if dfty != fty then .error .typeMismatch
            else
              match lookupPair? entry.offsets field with
              | some off =>
                  if decide (off + sz ≤ entry.size) then
                    .ok (.singlePtr
                      { alloc := d.alloc, offset := d.offset + off,
                        elem := core, isConst := d.isConst,
                        many := false } fty)
                  else .error .unsupportedLayout
              | none => .error .unsupportedLayout
        | _, _, _, _ => .error .unsupportedLayout
  | _ => .error .typeMismatch

/-- Pattern matching on a value. -/
def Pat.matches (p : Pat) (v : Val) : Bool :=
  match p with
  | .intExact n => decide (v.asNat? = some n)
  | .intRange lo hi =>
      match v.asNat? with
      | some n => decide (lo ≤ n ∧ n ≤ hi)
      | none => false
  | .enumVariant name =>
      match v with
      | .enum _ variant _ => variant == name
      | _ => false
  | .errorName name => decide (v.asErr? = some name)
  | .else_ => true

/-- The first matching arm of a switch, ignoring `else_` until the default. -/
def firstArm {β : Type} (arms : List (Pat × β)) (v : Val) : Option β :=
  match arms with
  | [] => none
  | (p, b) :: rest =>
      match p with
      | .else_ => firstArm rest v
      | _ => if Pat.matches p v then some b else firstArm rest v

/-- The modeled byte size of a type, using the layout table for a struct. -/
def sizeOfTy (lt : LayoutTable) (t : Ty) : Option Nat :=
  match t with
  | .strct name _ _ => (lt.lookup name).map (fun e => e.size)
  | _ => t.byteSize?

/-- Write the low bytes of `n` into a fresh allocation, little-endian. -/
def writeAllocNat (a : Alloc) (n : Nat) : Nat → Alloc
  | 0 => a
  | k + 1 => writeAllocNat (a.setByte k (UInt8.ofNat (n >>> (8 * k)))) n k

/-- Fuel-indexed count of trailing zero bits of a nonzero natural number: each
step inspects the low bit and shifts the number right. -/
def ctzNatAux (n : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
      if n % 2 = 1 then 0
      else 1 + ctzNatAux (n / 2) fuel

/-- Leading-zero count of a value in a width-`w` unsigned integer: each step
tests whether the current top bit is clear. Zero returns the full width. -/
def clzNatAux (n : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => if n < 2 ^ w then 1 + clzNatAux n w else 0

/-- The bytes of a string literal, before any decoding the source parser has
already performed on its escapes. -/
def stringLitBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- A fully initialized read-only allocation holding a string literal's bytes. -/
def stringLitAlloc (s : String) : Alloc :=
  let bs := stringLitBytes s
  { extent := bs.length
    bytes := fun j => bs.getD j 0
    init := fun j => decide (j < bs.length) }

/-- Read the first `k` bytes of a slice in order, checking bounds and
initialization through the model's slice read. -/
def sliceBytesAux (d : SliceDesc) (h : Heap) :
    Nat → Except AccessFault (List UInt8)
  | 0 => .ok []
  | k + 1 =>
      match sliceBytesAux d h k with
      | .error f => .error f
      | .ok bs =>
          match SliceOps.byteAt? d h k with
          | .error f => .error f
          | .ok b => .ok (bs ++ [b])

/-- The complete byte list of a slice, in index order. -/
def sliceBytes? (d : SliceDesc) (h : Heap) : Except AccessFault (List UInt8) :=
  sliceBytesAux d h d.length

/-- Unsigned byte-lexicographic order as a small code: `0` for less, `1` for
equal, `2` for greater. A shorter prefix sorts before its proper extension. -/
def byteOrderCode : List UInt8 → List UInt8 → Nat
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 2
  | x :: xs, y :: ys =>
      if x < y then 0 else if y < x then 2 else byteOrderCode xs ys

/-- Whether two byte slices have the source `std.mem.order(u8, a, b) != .gt`
result: `byteOrderCode a b` is not `2`. -/
def memOrderLe (a b : List UInt8) : Bool :=
  byteOrderCode a b != 2

/-- The base-10 digit value of one byte, or `none` for any non-digit. -/
def decimalDigitValue10? (c : UInt8) : Option Nat :=
  if 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 then some (c.toNat - 0x30)
  else none

/-- Accumulate the body of a Zig `std.fmt.parseInt(i32, …, 10)` after sign
stripping: underscores are skipped, digits are checked sequentially, and the
magnitude is bounded by `2^31` for a negative number and `2^31 - 1` otherwise.
The leading-zero branch keeps the magnitude in `Nat`, matching Zig's
`accumulate == 0` special case for a negative first digit. -/
def parseIntI32DecDigits (neg : Bool) (acc : Nat) (bs : List UInt8) :
    Except Nat Nat :=
  match bs with
  | [] => .ok acc
  | c :: rest =>
      if c.toNat = 0x5F then parseIntI32DecDigits neg acc rest
      else
        match decimalDigitValue10? c with
        | none => .error parseIntInvalidCharacterCode
        | some d =>
            let acc' := if acc = 0 then d else acc * 10 + d
            let bound := if neg then 2 ^ 31 else 2 ^ 31 - 1
            if acc' ≤ bound then parseIntI32DecDigits neg acc' rest
            else .error parseIntOverflowCode

/-- The sign-stripped body of Zig `std.fmt.parseInt(i32, buf, 10)`: a
nonempty slice whose first and last byte are not underscores, underscores
skipped, and base-10 digits checked against signed 32-bit overflow; returns
the two's-complement bit pattern or a `ParseIntError` code. -/
def parseIntI32DecBody (neg : Bool) (tail : List UInt8) : Except Nat Nat :=
  match tail with
  | [] => .error parseIntInvalidCharacterCode
  | _ =>
      if tail.head? = some 0x5F ||
          tail.reverse.head? = some 0x5F then
        .error parseIntInvalidCharacterCode
      else
        match parseIntI32DecDigits neg 0 tail with
        | .error e => .error e
        | .ok mag =>
            if neg then
              if mag = 0 then .ok 0 else .ok (2 ^ 32 - mag)
            else .ok mag

/-- Zig `std.fmt.parseInt(i32, buf, 10)`: an optional `+` or `-` followed by
the sign-stripped body. -/
def parseIntI32Dec (bs : List UInt8) : Except Nat Nat :=
  match bs with
  | [] => .error parseIntInvalidCharacterCode
  | b0 :: rest =>
      let neg := b0.toNat = 0x2D
      let tail := if b0.toNat = 0x2B || neg then rest else bs
      parseIntI32DecBody neg tail

/-! ## The machine -/

/-- The fuel-indexed machine. Every recursive call passes the predecessor of
`fuel`, so the definition is structurally recursive on fuel. -/
def runTask (p : Program) (o : ExternOracle) : Nat → Task → TaskRes
  | 0, _ => .exhausted
  | fuel + 1, .expr st e =>
      match e with
      | .unitLit _ => .ev (.ok (.scalar .unit) st)
      | .boolLit _ b => .ev (.ok (.scalar (.bool b)) st)
      | .intLit _ t v =>
          match Val.ofIntAt? t v with
          | some v' => .ev (.ok v' st)
          | none => .ev (.fault .typeMismatch)
      | .f64Lit _ bits => .ev (.ok (.scalar (.f64 bits)) st)
      | .strLit _ str =>
          let id := st.nextAlloc
          let bs := stringLitBytes str
          let h' := st.heap.setAlloc id (stringLitAlloc str)
          let d : SliceDesc :=
            ⟨id, 0, bs.length, Zjson.Core.AccessMode.readOnly⟩
          .ev (.ok (.slice d Ty.u8)
            { st with heap := h', nextAlloc := id + 1 })
      | .errLit _ t name => .ev (.ok (.err t name) st)
      | .nullLit _ t =>
          match t with
          | .optional elem => .ev (.ok (.opt elem none) st)
          | _ => .ev (.fault .typeMismatch)
      | .undefinedLit _ _ => .ev (.fault .undefinedValue)
      | .local _ x _ =>
          match Env.lookup st.env x with
          | some b => .ev (.ok b.val st)
          | none => .ev (.fault (.unboundLocal x))
      | .binop _ _ op a b =>
          match op with
          | .and =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                match va.asBool? with
                | some false => .ev (.ok (.scalar (.bool false)) st')
                | some true =>
                    evalThen (runTask p o fuel (.expr st' b)) (fun vb st'' =>
                      match vb.asBool? with
                      | some y => .ev (.ok (.scalar (.bool y)) st'')
                      | none => .ev (.fault .typeMismatch))
                | none => .ev (.fault .typeMismatch))
          | .or =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                match va.asBool? with
                | some true => .ev (.ok (.scalar (.bool true)) st')
                | some false =>
                    evalThen (runTask p o fuel (.expr st' b)) (fun vb st'' =>
                      match vb.asBool? with
                      | some y => .ev (.ok (.scalar (.bool y)) st'')
                      | none => .ev (.fault .typeMismatch))
                | none => .ev (.fault .typeMismatch))
          | _ =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                evalThen (runTask p o fuel (.expr st' b)) (fun vb st'' =>
                  match evalBin op va vb with
                  | .ok v => .ev (.ok v st'')
                  | .error f => .ev (.fault f)))
      | .unop _ _ op a =>
          evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
            match evalUn op va with
            | .ok v => .ev (.ok v st')
            | .error f => .ev (.fault f))
      | .cast _ k to a =>
          evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
            match evalCast k to va with
            | .ok v => .ev (.ok v st')
            | .error f => .ev (.fault f))
      | .index _ _ base idx =>
          evalThen (runTask p o fuel (.expr st base)) (fun vb st' =>
            evalThen (runTask p o fuel (.expr st' idx)) (fun vi st'' =>
              match evalIndex st''.heap vb vi with
              | .ok v => .ev (.ok v st'')
              | .error f => .ev (.fault f)))
      | .len _ a =>
          evalThen (runTask p o fuel (.expr st a)) (fun v st' =>
            match v with
            | .array _ elems => .ev (.ok (.scalar (.int false 64 elems.length)) st')
            | .slice d elem =>
                match elem.byteSize? with
                | some sz =>
                    if sz = 0 then .ev (.fault .unsupportedLayout)
                    else .ev (.ok (.scalar (.int false 64 (d.length / sz))) st')
                | none => .ev (.fault .unsupportedLayout)
            | _ => .ev (.fault .typeMismatch))
      | .subslice _ _ a lo hi =>
          evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
            evalThen (runTask p o fuel (.expr st' lo)) (fun vl st'' =>
              evalThen (runTask p o fuel (.expr st'' hi)) (fun vh st''' =>
                match va, vl.asNat?, vh.asNat? with
                | .slice d elem, some l, some h =>
                    match elem.byteSize? with
                    | some sz =>
                        match Slice.subslice? d (l * sz) (h * sz) with
                        | .ok d' => .ev (.ok (.slice d' elem) st''')
                        | .error f => .ev (.fault (.mem f))
                    | none => .ev (.fault .unsupportedLayout)
                | .manyPtr d elem, some l, some h =>
                    match PtrOps.subslice? d elem l h with
                    | .ok sd => .ev (.ok (.slice sd elem) st''')
                    | .error f => .ev (.fault (liftAccess f))
                | _, _, _ => .ev (.fault .typeMismatch))))
      | .field _ _ a name =>
          evalThen (runTask p o fuel (.expr st a)) (fun v st' =>
            match v with
            | .singlePtr d elemTy =>
                match readPtrField? p d elemTy name st'.heap with
                | .ok f => .ev (.ok f st')
                | .error f => .ev (.fault f)
            | _ =>
                match v.field? name with
                | some f => .ev (.ok f st')
                | none => .ev (.fault (.badField name)))
      | .unwrapOpt _ _ a =>
          evalThen (runTask p o fuel (.expr st a)) (fun v st' =>
            match v with
            | .opt _ (some x) => .ev (.ok x st')
            | .opt _ none => .ev (.fault .nullUnwrap)
            | _ => .ev (.fault .typeMismatch))
      | .orelseE _ _ a d =>
          evalThen (runTask p o fuel (.expr st a)) (fun v st' =>
            match v with
            | .opt _ (some x) => .ev (.ok x st')
            | .opt _ none => runTask p o fuel (.expr st' d)
            | _ => .ev (.fault .typeMismatch))
      | .catchE _ _ _ a x d =>
          evalThen (runTask p o fuel (.expr st a)) (fun v st' =>
            match v with
            | .ok _ ok => .ev (.ok ok st')
            | .err t name =>
                let st'' := { st' with env := ⟨x, .err t name, .const⟩ :: st'.env }
                runTask p o fuel (.expr st'' d)
            | _ => .ev (.fault .typeMismatch))
      | .tryE _ _ _ a =>
          evalThen (runTask p o fuel (.expr st a)) (fun v st' =>
            match v with
            | .ok _ ok => .ev (.ok ok st')
            | .err _ name => .ev (.err name st')
            | _ => .ev (.fault .typeMismatch))
      | .switchE _ _ scrut arms dflt =>
          evalThen (runTask p o fuel (.expr st scrut)) (fun v st' =>
            match firstArm arms v with
            | some body => runTask p o fuel (.expr st' body)
            | none =>
                match dflt with
                | some body => runTask p o fuel (.expr st' body)
                | none => .ev (.fault .noMatch))
      | .ifE _ _ cond thenE elseE =>
          evalThen (runTask p o fuel (.expr st cond)) (fun v st' =>
            match v.asBool? with
            | some true => runTask p o fuel (.expr st' thenE)
            | some false => runTask p o fuel (.expr st' elseE)
            | none => .ev (.fault .typeMismatch))
      | .call _ fid _ args =>
          argsThen (runTask p o fuel (.args st args)) (fun vs st' =>
            match (runTask p o fuel (.call fid vs st')).asRun with
            | .ok v st'' => .ev (.ok v st'')
            | .err e st'' => .ev (.err e st'')
            | .fault f => .ev (.fault f)
            | .exhausted => .exhausted)
      | .callExtern _ fid _ args =>
          argsThen (runTask p o fuel (.args st args)) (fun vs st' =>
            match o.call fid vs st'.heap with
            | some (.ok (v, h')) => .ev (.ok v { st' with heap := h' })
            | some (.error err) => .ev (.err err st')
            | none => .ev (.fault (.unmodeledExtern fid)))
      | .callIndirect _ _ callee args =>
          evalThen (runTask p o fuel (.expr st callee)) (fun cv st' =>
            argsThen (runTask p o fuel (.args st' args)) (fun vs st'' =>
              match cv with
              | .fnPtr _ fid =>
                  match (runTask p o fuel (.call fid vs st'')).asRun with
                  | .ok v stF => .ev (.ok v stF)
                  | .err e stF => .ev (.err e stF)
                  | .fault f => .ev (.fault f)
                  | .exhausted => .exhausted
              | _ => .ev (.fault .typeMismatch)))
      | .builtin _ ty b args =>
          match b, args with
          | .splat, args =>
              argsThen (runTask p o fuel (.args st args)) (fun vs st' =>
                match ty, vs with
                | .vector n elem, [va] =>
                    if va.hasTy elem then
                      .ev (.ok (.vector elem (List.replicate n va)) st')
                    else .ev (.fault .typeMismatch)
                | .array n elem, [va] =>
                    if va.hasTy elem then
                      .ev (.ok (.array elem (List.replicate n va)) st')
                    else .ev (.fault .typeMismatch)
                | .vector _ _, [] => .ev (.fault .arityMismatch)
                | .vector _ _, _ :: _ :: _ => .ev (.fault .arityMismatch)
                | .array _ _, [] => .ev (.fault .arityMismatch)
                | .array _ _, _ :: _ :: _ => .ev (.fault .arityMismatch)
                | _, _ => .ev (.fault .typeMismatch))
          | .sizeOf, [.typeRef _ t] =>
              match sizeOfTy p.layout t with
              | some n => .ev (.ok (.scalar (.int false 64 n)) st)
              | none => .ev (.fault .unsupportedLayout)
          | .offsetOf, [.typeRef _ t, .strLit _ f] =>
              match t with
              | .strct name _ _ =>
                  match (p.layout.lookup name).bind (fun e => lookupPair? e.offsets f) with
                  | some n => .ev (.ok (.scalar (.int false 64 n)) st)
                  | none => .ev (.fault .unsupportedLayout)
              | _ => .ev (.fault .unsupportedLayout)
          | .max, [a, b] =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                evalThen (runTask p o fuel (.expr st' b)) (fun vb st'' =>
                  match va.asNat?, vb.asNat? with
                  | some m, some n => .ev (.ok (if m ≤ n then vb else va) st'')
                  | _, _ => .ev (.fault .typeMismatch)))
          | .min, [a, b] =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                evalThen (runTask p o fuel (.expr st' b)) (fun vb st'' =>
                  match va.asNat?, vb.asNat? with
                  | some m, some n => .ev (.ok (if m ≤ n then va else vb) st'')
                  | _, _ => .ev (.fault .typeMismatch)))
          | .reduceOr, [a] =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                match ty, va with
                | .int false w, .vector e xs =>
                    if e == ty then
                      match vectorOrNat w xs with
                      | some m => .ev (.ok (.scalar (.int false w m)) st')
                      | none => .ev (.fault .typeMismatch)
                    else .ev (.fault .typeMismatch)
                | _, _ => .ev (.fault .typeMismatch))
          | .ctz, [a] =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                match ty, va.ty?, va.asNat? with
                | .int false w, some (.int false w'), some n =>
                    if (w == w') && decide (0 < w ∧ w ≤ 64) then
                      if n = 0 then .ev (.fault .undefinedValue)
                      else if n < 2 ^ w then
                        match Val.ofIntAt? (.int false w) (ctzNatAux n w) with
                        | some v => .ev (.ok v st')
                        | none => .ev (.fault .typeMismatch)
                      else .ev (.fault .typeMismatch)
                    else .ev (.fault .typeMismatch)
                | _, _, _ => .ev (.fault .typeMismatch))
          | .clz, [a] =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                match ty, va.ty?, va.asNat? with
                | .int false rw, some (.int false w), some n =>
                    if (rw == Nat.log2 w + 1) && decide (0 < w ∧ w ≤ 64) then
                      if n = 0 then .ev (.fault .undefinedValue)
                      else if n < 2 ^ w then
                        match Val.ofIntAt? (.int false rw) (clzNatAux n w) with
                        | some v => .ev (.ok v st')
                        | none => .ev (.fault .typeMismatch)
                      else .ev (.fault .typeMismatch)
                    else .ev (.fault .typeMismatch)
                | _, _, _ => .ev (.fault .typeMismatch))
          | .intFromBool, [a] =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                match ty, va.asBool? with
                | .int false w, some b =>
                    if decide (0 < w ∧ w ≤ 64) then
                      match Val.ofIntAt? (.int false w) (if b then 1 else 0) with
                      | some v => .ev (.ok v st')
                      | none => .ev (.fault .typeMismatch)
                    else .ev (.fault .typeMismatch)
                | _, _ => .ev (.fault .typeMismatch))
          | .atomicLoad order, [a] =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                match va with
                | .singlePtr d elem =>
                    if order.loadOK && (elem == ty) && atomicElemOK ty then
                      match liftAccessExcept (PtrOps.readVal? d elem st'.heap 0) with
                      | .ok v => .ev (.ok v st')
                      | .error f => .ev (.fault f)
                    else .ev (.fault .typeMismatch)
                | _ => .ev (.fault .typeMismatch))
          | .atomicStore order, [a, b] =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                evalThen (runTask p o fuel (.expr st' b)) (fun vb st'' =>
                  match va with
                  | .singlePtr d elem =>
                      if order.storeOK && ty == Ty.unit && !d.isConst &&
                          atomicElemOK elem && vb.hasTy elem then
                        match liftAccessExcept (PtrOps.writeVal? d elem st''.heap 0 vb) with
                        | .ok h' => .ev (.ok (.scalar .unit)
                            { st'' with heap := h' })
                        | .error f => .ev (.fault f)
                      else .ev (.fault .typeMismatch)
                  | _ => .ev (.fault .typeMismatch)))
          | .memset, [d, v] =>
              evalThen (runTask p o fuel (.expr st d)) (fun vd st' =>
                evalThen (runTask p o fuel (.expr st' v)) (fun vv st'' =>
                  match vd with
                  | .slice sd elem =>
                      match liftAccessExcept (SliceOps.memset? sd elem st''.heap vv) with
                      | .ok h' => .ev (.ok (.scalar .unit) { st'' with heap := h' })
                      | .error f => .ev (.fault f)
                  | _ => .ev (.fault .typeMismatch)))
          | .memcpy, [d, src] =>
              evalThen (runTask p o fuel (.expr st d)) (fun vd st' =>
                evalThen (runTask p o fuel (.expr st' src)) (fun vs st'' =>
                  match vd, vs with
                  | .slice dd de, .slice ds se =>
                      if de == se then
                        match liftAccessExcept (SliceOps.memcpy? dd ds de st''.heap) with
                        | .ok h' => .ev (.ok (.scalar .unit) { st'' with heap := h' })
                        | .error f => .ev (.fault f)
                      else .ev (.fault .typeMismatch)
                  | _, _ => .ev (.fault .typeMismatch)))
          | .memOrder, [a, b] =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                evalThen (runTask p o fuel (.expr st' b)) (fun vb st'' =>
                  match va, vb with
                  | .slice da ea, .slice db eb =>
                      if ea == Ty.u8 && eb == Ty.u8 then
                        match sliceBytes? da st''.heap with
                        | .error f => .ev (.fault (liftAccess f))
                        | .ok la =>
                            match sliceBytes? db st''.heap with
                            | .error f => .ev (.fault (liftAccess f))
                            | .ok lb =>
                                match Val.ofIntAt? Ty.u8
                                    (byteOrderCode la lb) with
                                | some v => .ev (.ok v st'')
                                | none => .ev (.fault .typeMismatch)
                      else .ev (.fault .typeMismatch)
                  | _, _ => .ev (.fault .typeMismatch)))
          | .parseIntI32, [a] =>
              evalThen (runTask p o fuel (.expr st a)) (fun va st' =>
                match va with
                | .slice d elem =>
                    if elem == Ty.u8 then
                      match sliceBytes? d st'.heap with
                      | .error f => .ev (.fault (liftAccess f))
                      | .ok bs =>
                          match parseIntI32Dec bs with
                          | .ok n =>
                              match Val.ofIntAt? Ty.i32 n with
                              | some v => .ev (.ok (.ok parseIntErrorTy v) st')
                              | none => .ev (.fault .typeMismatch)
                          | .error code =>
                              .ev (.ok (.err parseIntErrorTy code) st')
                    else .ev (.fault .typeMismatch)
                | _ => .ev (.fault .typeMismatch))
          | .sliceToEnd, [base, lo] =>
              evalThen (runTask p o fuel (.expr st base)) (fun v st' =>
                evalThen (runTask p o fuel (.expr st' lo)) (fun vl st'' =>
                  match v, vl.asNat? with
                  | .slice d elem, some l =>
                      match elem.byteSize? with
                      | some sz =>
                          match Slice.subslice? d (l * sz) d.length with
                          | .ok d' => .ev (.ok (.slice d' elem) st'')
                          | .error f => .ev (.fault (.mem f))
                      | none => .ev (.fault .unsupportedLayout)
                  | _, _ => .ev (.fault .typeMismatch)))
          | .fieldSlice fname, [base, lo] =>
              evalThen (runTask p o fuel (.expr st base)) (fun v st' =>
                evalThen (runTask p o fuel (.expr st' lo)) (fun vl st'' =>
                  match v, vl.asNat? with
                  | .singlePtr d elemTy, some l =>
                      match evalFieldSlice p d elemTy fname ty l none with
                      | .ok v => .ev (.ok v st'')
                      | .error f => .ev (.fault f)
                  | _, _ => .ev (.fault .typeMismatch)))
          | .fieldSlice fname, [base, lo, hi] =>
              evalThen (runTask p o fuel (.expr st base)) (fun v st' =>
                evalThen (runTask p o fuel (.expr st' lo)) (fun vl st'' =>
                  evalThen (runTask p o fuel (.expr st'' hi)) (fun vh st''' =>
                    match v, vl.asNat?, vh.asNat? with
                    | .singlePtr d elemTy, some l, some hgt =>
                        match evalFieldSlice p d elemTy fname ty l (some hgt) with
                        | .ok v => .ev (.ok v st''')
                        | .error f => .ev (.fault f)
                    | _, _, _ => .ev (.fault .typeMismatch))))
          | _, _ => .ev (.fault .unsupported)
      | .typeRef _ _ => .ev (.fault (.unmodeledComptime "type reference"))
      | .structLit _ t fields =>
          let names := fields.map (fun (n, _) => n)
          argsThen (runTask p o fuel (.args st (fields.map (fun (_, e) => e)))) (fun vs st' =>
            .ev (.ok (.strct t (names.zip vs)) st'))
      | .arrayLit _ t elems =>
          match t with
          | .array _ elem =>
              argsThen (runTask p o fuel (.args st elems)) (fun vs st' =>
                .ev (.ok (.array elem vs) st'))
          | _ => .ev (.fault .typeMismatch)
      | .addrOf _ ty a =>
          match a with
          | .field _ fty base field =>
              evalThen (runTask p o fuel (.expr st base)) (fun v st' =>
                match v, ty with
                | .singlePtr d elemTy, .ptr false tfty =>
                    if fty != tfty then .ev (.fault .typeMismatch)
                    else if d.isConst then .ev (.fault .typeMismatch)
                    else
                      match addrOfField? p d elemTy field tfty with
                      | .ok v => .ev (.ok v st')
                      | .error f => .ev (.fault f)
                | _, _ => .ev (.fault .typeMismatch))
          | _ =>
              evalThen (runTask p o fuel (.expr st a)) (fun v st' =>
                match a.ty.byteSize?, v.asNat?, a.ty.toCoreTy? with
                | some sz, some n, some core =>
                    let id := st'.nextAlloc
                    let alloc := writeAllocNat (Alloc.empty sz) n sz
                    let h' := st'.heap.setAlloc id alloc
                    let ptr : PtrDesc := ⟨id, 0, core, false, false⟩
                    .ev (.ok (.singlePtr ptr a.ty)
                      { st' with heap := h', nextAlloc := id + 1 })
                | _, _, _ => .ev (.fault .unsupported))
      | .deref _ _ a =>
          evalThen (runTask p o fuel (.expr st a)) (fun v st' =>
            match v with
            | .singlePtr d elem =>
                match liftAccessExcept (PtrOps.readElem? d elem st'.heap) with
                | .ok x => .ev (.ok x st')
                | .error f => .ev (.fault f)
            | .manyPtr d elem =>
                match liftAccessExcept (PtrOps.readElem? d elem st'.heap) with
                | .ok x => .ev (.ok x st')
                | .error f => .ev (.fault f)
            | _ => .ev (.fault .typeMismatch))
      | .comptimeConst _ ty name =>
          match p.globals.find? (fun d => d.name == name) with
          | some g =>
              if g.ty == ty then
                match Val.ofIntAt? g.ty g.value with
                | some v => .ev (.ok v st)
                | none => .ev (.fault .typeMismatch)
              else .ev (.fault .typeMismatch)
          | none => .ev (.fault (.unmodeledComptime name))
      | .tableConst _ ty name =>
          match p.tables.find? (fun d => d.name == name) with
          | some d =>
              if d.ty == ty then
                match d.value.toVal? ty with
                | some v => .ev (.ok v st)
                | none => .ev (.fault .typeMismatch)
              else .ev (.fault .typeMismatch)
          | none => .ev (.fault (.unmodeledComptime name))
  | fuel + 1, .args st es =>
      match es with
      | [] => .evArgs (.ok [] st)
      | e :: rest =>
          evalThen (runTask p o fuel (.expr st e)) (fun v st' =>
            argsThen (runTask p o fuel (.args st' rest)) (fun vs st'' =>
              .evArgs (.ok (v :: vs) st'')))
  | fuel + 1, .stmt st s =>
      match s with
      | .skip _ => .ex (.normal st)
      | .seq _ a b =>
          execThen (runTask p o fuel (.stmt st a)) (fun st' =>
            runTask p o fuel (.stmt st' b))
      | .decl _ m x _ init body =>
          evalThenExitVal (runTask p o fuel (.expr st init)) (fun v st' =>
            runTask p o fuel (.stmt { st' with env := ⟨x, v, m⟩ :: st'.env } body))
      | .assign _ x rhs =>
          evalThenExitVal (runTask p o fuel (.expr st rhs)) (fun v st' =>
            match Env.assign? st'.env x v with
            | .ok env' => .ex (.normal { st' with env := env' })
            | .error (.unbound _) => .ex (.faulted (.unboundLocal x))
            | .error (.constAssign _) => .ex (.faulted (.constAssign x)))
      | .store _ base idx rhs =>
          evalThenExitVal (runTask p o fuel (.expr st base)) (fun vb st' =>
            evalThenExitVal (runTask p o fuel (.expr st' idx)) (fun vi st'' =>
              evalThenExitVal (runTask p o fuel (.expr st'' rhs)) (fun vv st''' =>
                match vb, vi.asNat? with
                | .slice d elem, some i =>
                    match SliceOps.writeElem? d elem st'''.heap i vv with
                    | .ok h' => .ex (.normal { st''' with heap := h' })
                    | .error f => .ex (.faulted (liftAccess f))
                | .manyPtr d elem, some i =>
                    match PtrOps.writeVal? d elem st'''.heap i vv with
                    | .ok h' => .ex (.normal { st''' with heap := h' })
                    | .error f => .ex (.faulted (liftAccess f))
                | .singlePtr d elem, some 0 =>
                    match PtrOps.writeVal? d elem st'''.heap 0 vv with
                    | .ok h' => .ex (.normal { st''' with heap := h' })
                    | .error f => .ex (.faulted (liftAccess f))
                | _, _ => .ex (.faulted .typeMismatch))))
      | .storeField _ base field rhs =>
          evalThenExitVal (runTask p o fuel (.expr st base)) (fun vb st' =>
            evalThenExitVal (runTask p o fuel (.expr st' rhs)) (fun vv st'' =>
              match base with
              | .local _ x _ =>
                  match vb, Env.lookup st''.env x with
                  | .strct t fields, some b =>
                      match t with
                      | .strct name ext fts =>
                          if (lookupPair? fields field).isSome then
                            let fields' := fields.map (fun (n, v) => if n == field then (n, vv) else (n, v))
                            match Env.assign? st''.env x (.strct (.strct name ext fts) fields') with
                            | .ok env' => .ex (.normal { st'' with env := env' })
                            | .error _ => .ex (.faulted (.constAssign x))
                          else .ex (.faulted (.badField field))
                      | _ => .ex (.faulted (.badField field))
                  | .singlePtr d elemTy, some _ =>
                      match storePtrField? p d elemTy field vv st''.heap with
                      | .ok h' => .ex (.normal { st'' with heap := h' })
                      | .error f => .ex (.faulted f)
                  | _, _ => .ex (.faulted (.badField field))
              | _ => .ex (.faulted .unsupported)))
      | .block _ body =>
          let outer := st.defers
          let r := (runTask p o fuel (.stmt { st with defers := [] } body)).asExit
          let finish (st' : State) (onError : Bool) (k : State → TaskRes) : TaskRes :=
            match (runTask p o fuel (.defers { st' with defers := [] } onError st'.defers.reverse)).asDefs with
            | .ok st'' => k { st'' with defers := outer }
            | .error f => .ex (.faulted f)
          match r with
          | .normal st' => finish st' false (fun st'' => .ex (.normal st''))
          | .returned v st' => finish st' false (fun st'' => .ex (.returned v st''))
          | .errored e st' => finish st' true (fun st'' => .ex (.errored e st''))
          | .broke st' => finish st' false (fun st'' => .ex (.broke st''))
          | .continued st' => finish st' false (fun st'' => .ex (.continued st''))
          | .faulted f => .ex (.faulted f)
          | .exhausted => .exhausted
      | .ite _ cond t e =>
          evalThenExitVal (runTask p o fuel (.expr st cond)) (fun v st' =>
            match v.asBool? with
            | some true => runTask p o fuel (.stmt st' t)
            | some false => runTask p o fuel (.stmt st' e)
            | none => .ex (.faulted .typeMismatch))
      | .ifOpt _ scrut x t e =>
          evalThenExitVal (runTask p o fuel (.expr st scrut)) (fun v st' =>
            match v with
            | .opt _ (some payload) =>
                runTask p o fuel (.stmt { st' with env := ⟨x, payload, .const⟩ :: st'.env } t)
            | .opt _ none => runTask p o fuel (.stmt st' e)
            | _ => .ex (.faulted .typeMismatch))
      | .while _ cond cont body =>
          runTask p o fuel (.loop st cond cont body)
      | .inlineFor _ n x body =>
          runTask p o fuel (.inlineFor st 0 n x body)
      | .sliceFor _ iter x body =>
          evalThenExitVal (runTask p o fuel (.expr st iter)) (fun v st' =>
            match v with
            | .slice d elem =>
                match SliceOps.elemCount? d elem with
                | some n => runTask p o fuel (.sliceFor st' d elem 0 n x body)
                | none => .ex (.faulted .unsupportedLayout)
            | _ => .ex (.faulted .typeMismatch))
      | .brk _ => .ex (.broke st)
      | .cont _ => .ex (.continued st)
      | .ret _ e =>
          evalThenExitVal (runTask p o fuel (.expr st e)) (fun v st' => .ex (.returned v st'))
      | .tryStmt _ e x body =>
          evalThenExitVal (runTask p o fuel (.expr st e)) (fun v st' =>
            match v with
            | .ok _ payload =>
                runTask p o fuel (.stmt { st' with env := ⟨x, payload, .const⟩ :: st'.env } body)
            | .err _ name => .ex (.errored name st')
            | _ => .ex (.faulted .typeMismatch))
      | .switchStmt _ scrut arms dflt =>
          evalThenExitVal (runTask p o fuel (.expr st scrut)) (fun v st' =>
            match firstArm arms v with
            | some body => runTask p o fuel (.stmt st' body)
            | none =>
                match dflt with
                | some body => runTask p o fuel (.stmt st' body)
                | none => .ex (.faulted .noMatch))
      | .deferStmt _ body => .ex (.normal { st with defers := st.defers ++ [⟨false, body⟩] })
      | .errdeferStmt _ body => .ex (.normal { st with defers := st.defers ++ [⟨true, body⟩] })
      | .exprStmt _ e =>
          evalThenExit (runTask p o fuel (.expr st e)) (fun st' => .ex (.normal st'))
      | .comptimeCheck _ _ _ => .ex (.normal st)
  | fuel + 1, .call fid args st =>
      match p.func? fid with
      | none => .run (.fault (.missingFunction fid))
      | some f =>
          if args.length ≠ f.params.length then .run (.fault .arityMismatch)
          else
            let outerDefers := st.defers
            let paramEnv := Env.ofParams f.params args
            let body := Stmt.block f.span f.body
            let r := (runTask p o fuel (.stmt { st with env := paramEnv, defers := [] } body)).asExit
            let restore := fun st' => { st' with env := st.env, defers := outerDefers }
            match r with
            | .normal st' =>
                if f.ret == .unit then .run (.ok (.scalar .unit) (restore st'))
                else
                  match f.ret with
                  | .errorUnion _ .unit =>
                      .run (.ok (.ok f.ret (.scalar .unit)) (restore st'))
                  | _ => .run (.fault .noReturn)
            | .returned v st' =>
                if v.hasTy f.ret then .run (.ok v (restore st'))
                else
                  match f.ret with
                  | .errorUnion errs ok =>
                      if v.hasTy ok then .run (.ok (.ok f.ret v) (restore st'))
                      else
                        match v with
                        | .err _ n =>
                            if errs.contains n then .run (.ok (.err f.ret n) (restore st'))
                            else .run (.fault .typeMismatch)
                        | _ => .run (.fault .typeMismatch)
                  | _ => .run (.fault .typeMismatch)
            | .errored e st' =>
                match f.ret with
                | .errorUnion errs _ =>
                    if errs.contains e then .run (.ok (.err f.ret e) (restore st'))
                    else .run (.fault .typeMismatch)
                | _ => .run (.fault .typeMismatch)
            | .broke _ => .run (.fault .unsupported)
            | .continued _ => .run (.fault .unsupported)
            | .faulted f' => .run (.fault f')
            | .exhausted => .exhausted
  | fuel + 1, .defers st onError ds =>
      match ds with
      | [] => .defs (.ok st)
      | d :: rest =>
          if d.isErr && !onError then
            runTask p o fuel (.defers st onError rest)
          else
            let r := (runTask p o fuel (.stmt { st with defers := [] } d.body)).asExit
            match r with
            | .normal st' =>
                match (runTask p o fuel (.defers { st' with defers := [] } onError st'.defers)).asDefs with
                | .ok st'' => runTask p o fuel (.defers st'' onError rest)
                | .error f => .defs (.error f)
            | .faulted f => .defs (.error f)
            | _ => .defs (.error .unsupported)
  | fuel + 1, .loop st cond cont body =>
      evalThenExitVal (runTask p o fuel (.expr st cond)) (fun v st' =>
        match v.asBool? with
        | some false => .ex (.normal st')
        | some true =>
            let r := (runTask p o fuel (.stmt st' body)).asExit
            match r with
            | .normal st'' =>
                match cont with
                | some c =>
                    evalThenExit (runTask p o fuel (.expr st'' c)) (fun st''' =>
                      runTask p o fuel (.loop st''' cond cont body))
                | none => runTask p o fuel (.loop st'' cond cont body)
            | .continued st'' =>
                match cont with
                | some c =>
                    evalThenExit (runTask p o fuel (.expr st'' c)) (fun st''' =>
                      runTask p o fuel (.loop st''' cond cont body))
                | none => runTask p o fuel (.loop st'' cond cont body)
            | .broke st'' => .ex (.normal st'')
            | .returned v st'' => .ex (.returned v st'')
            | .errored e st'' => .ex (.errored e st'')
            | .faulted f => .ex (.faulted f)
            | .exhausted => .exhausted
        | none => .ex (.faulted .typeMismatch))
  | fuel + 1, .inlineFor st k n x body =>
      if k ≥ n then .ex (.normal st)
      else
        let st' := { st with env := ⟨x, .scalar (.int false 64 k), .const⟩ :: st.env }
        let envOut := st.env
        match (runTask p o fuel (.stmt st' body)).asExit with
        | .normal st'' =>
            runTask p o fuel (.inlineFor { st'' with env := envOut } (k + 1) n x body)
        | .continued st'' =>
            runTask p o fuel (.inlineFor { st'' with env := envOut } (k + 1) n x body)
        | .broke st'' => .ex (.normal { st'' with env := envOut })
        | .returned v st'' => .ex (.returned v st'')
        | .errored e st'' => .ex (.errored e st'')
        | .faulted f => .ex (.faulted f)
        | .exhausted => .exhausted
  | fuel + 1, .sliceFor st d elem k n x body =>
      if k ≥ n then .ex (.normal st)
      else
        match SliceOps.readElem? d elem st.heap k with
        | .error f => .ex (.faulted (liftAccess f))
        | .ok v =>
            let stBody : State := { st with env := ⟨x, v, .const⟩ :: st.env }
            match (runTask p o fuel (.stmt stBody body)).asExit with
            | .normal st'' =>
                runTask p o fuel (.sliceFor { st'' with env := Env.drop st''.env x } d elem (k + 1) n x body)
            | .continued st'' =>
                runTask p o fuel (.sliceFor { st'' with env := Env.drop st''.env x } d elem (k + 1) n x body)
            | .broke st'' => .ex (.normal { st'' with env := Env.drop st''.env x })
            | .returned v st'' => .ex (.returned v { st'' with env := Env.drop st''.env x })
            | .errored e st'' => .ex (.errored e { st'' with env := Env.drop st''.env x })
            | .faulted f => .ex (.faulted f)
            | .exhausted => .exhausted
termination_by fuel => fuel
decreasing_by all_goals omega

/-! ## Vector correctness facts -/

private theorem vectorBoolNatAux_bound (i : Nat) (xs : List Val) (m : Nat)
    (h : vectorBoolNatAux i xs = some m) :
    m + 2 ^ i ≤ 2 ^ (i + xs.length) := by
  induction xs generalizing i m with
  | nil =>
      simp only [vectorBoolNatAux, Option.some.injEq] at h
      subst h
      simp
  | cons x xs ih =>
      cases x with
      | scalar s =>
          cases s with
          | bool b =>
              simp only [vectorBoolNatAux] at h
              cases hr : vectorBoolNatAux (i + 1) xs with
              | none => simp [hr] at h
              | some mr =>
                  have hm := ih (i + 1) mr hr
                  simp only [hr, Option.some.injEq] at h
                  subst h
                  have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by
                    rw [Nat.pow_succ]
                    omega
                  have hle : 2 ^ i ≤ 2 ^ (i + 1) :=
                    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                  have hexp : i + (xs.length + 1) = i + 1 + xs.length := by omega
                  cases b with
                  | true =>
                      have heq : (if true = true then 2 ^ i + mr else mr) + 2 ^ i =
                          mr + 2 ^ (i + 1) := by
                        simp [hpow, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
                      rw [heq]
                      have hlen : (Val.scalar (SVal.bool true) :: xs).length =
                          xs.length + 1 := rfl
                      rw [hlen, hexp]
                      exact hm
                  | false =>
                      have heq : (if false = true then 2 ^ i + mr else mr) + 2 ^ i =
                          mr + 2 ^ i := by simp
                      rw [heq]
                      have hlen : (Val.scalar (SVal.bool false) :: xs).length =
                          xs.length + 1 := rfl
                      rw [hlen, hexp]
                      exact Nat.le_trans (Nat.add_le_add_left hle mr) hm
          | unit => simp [vectorBoolNatAux] at h
          | int _ _ _ => simp [vectorBoolNatAux] at h
          | f64 _ => simp [vectorBoolNatAux] at h
      | slice _ _ => simp [vectorBoolNatAux] at h
      | manyPtr _ _ => simp [vectorBoolNatAux] at h
      | singlePtr _ _ => simp [vectorBoolNatAux] at h
      | opt _ _ => simp [vectorBoolNatAux] at h
      | array _ _ => simp [vectorBoolNatAux] at h
      | vector _ _ => simp [vectorBoolNatAux] at h
      | err _ _ => simp [vectorBoolNatAux] at h
      | ok _ _ => simp [vectorBoolNatAux] at h
      | enum _ _ _ => simp [vectorBoolNatAux] at h
      | strct _ _ => simp [vectorBoolNatAux] at h
      | fnPtr _ _ => simp [vectorBoolNatAux] at h

/-- A lazy logical `and` whose left operand evaluates to `false` returns `false`
without evaluating the right operand. -/
theorem runTask_binop_and_false (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (a b : Expr)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.bool false)) st')) :
    runTask p o (fuel + 1) (.expr st (.binop s ty .and a b)) =
      .ev (.ok (.scalar (.bool false)) st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, Val.asBool?]

/-- A lazy logical `and` whose left operand evaluates to `true` evaluates the
right operand at the same fuel and returns its boolean value. -/
theorem runTask_binop_and_true (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' st'' : State) (s : Span) (ty : Ty) (a b : Expr) (y : Bool)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.bool true)) st'))
    (hb : runTask p o fuel (.expr st' b) =
      .ev (.ok (.scalar (.bool y)) st'')) :
    runTask p o (fuel + 1) (.expr st (.binop s ty .and a b)) =
      .ev (.ok (.scalar (.bool y)) st'') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, Val.asBool?, hb]

/-- A lazy logical `or` whose left operand evaluates to `true` returns `true`
without evaluating the right operand. -/
theorem runTask_binop_or_true (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (a b : Expr)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.bool true)) st')) :
    runTask p o (fuel + 1) (.expr st (.binop s ty .or a b)) =
      .ev (.ok (.scalar (.bool true)) st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, Val.asBool?]

/-- A lazy logical `or` whose left operand evaluates to `false` evaluates the
right operand at the same fuel and returns its boolean value. -/
theorem runTask_binop_or_false (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' st'' : State) (s : Span) (ty : Ty) (a b : Expr) (y : Bool)
    (ha : runTask p o fuel (.expr st a) =
      .ev (.ok (.scalar (.bool false)) st'))
    (hb : runTask p o fuel (.expr st' b) =
      .ev (.ok (.scalar (.bool y)) st'')) :
    runTask p o (fuel + 1) (.expr st (.binop s ty .or a b)) =
      .ev (.ok (.scalar (.bool y)) st'') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, Val.asBool?, hb]

theorem vectorBoolNat_lt (xs : List Val) (w m : Nat)
    (h : vectorBoolNat xs = some m) (hlen : xs.length ≤ w) :
    m < 2 ^ w := by
  have hb := vectorBoolNatAux_bound 0 xs m h
  have hlt : m < 2 ^ xs.length := by
    have h1 : m + 1 ≤ 2 ^ xs.length := by simpa using hb
    omega
  have hpowle := Nat.pow_le_pow_right (by decide : 0 < 2) hlen
  omega

theorem evalBin_vector_eq (e1 e2 : Ty) (xs ys : List Val)
    (he : (e1 == e2) = true) (hlen : xs.length = ys.length) :
    evalBin .eq (.vector e1 xs) (.vector e2 ys) =
      .ok (.vector .bool
        ((xs.zip ys).map (fun p => .scalar (.bool (p.1 == p.2))))) := by
  simp [evalBin, he, hlen]

theorem evalBin_vector_ne (e1 e2 : Ty) (xs ys : List Val)
    (he : (e1 == e2) = true) (hlen : xs.length = ys.length) :
    evalBin .ne (.vector e1 xs) (.vector e2 ys) =
      .ok (.vector .bool
        ((xs.zip ys).map (fun p => .scalar (.bool (p.1 != p.2))))) := by
  simp [evalBin, he, hlen]

theorem evalBin_vector_cmp (op : BinOp)
    (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    (e1 e2 : Ty) (xs ys zs : List Val)
    (he : (e1 == e2) = true) (hlen : xs.length = ys.length)
    (hmap : vectorLaneMap2 (vectorCmpLane op) xs ys = some zs) :
    evalBin op (.vector e1 xs) (.vector e2 ys) = .ok (.vector .bool zs) := by
  rcases hop with rfl | rfl | rfl | rfl <;> simp [evalBin, hmap]

theorem evalBin_vector_bitwise (op : BinOp)
    (hop : op = .bitAnd ∨ op = .bitOr ∨ op = .bitXor)
    (e : Ty) (xs ys zs : List Val)
    (hlen : xs.length = ys.length)
    (hmap : vectorLaneMap2 (vectorBitLane op) xs ys = some zs) :
    evalBin op (.vector e xs) (.vector e ys) = .ok (.vector e zs) := by
  have he : (e == e) = true := Ty.eq_refl e
  rcases hop with rfl | rfl | rfl <;> simp [evalBin, he, hmap]

theorem evalCast_bitCast_vector_bool (w : Nat) (xs : List Val) (m : Nat)
    (hlen : xs.length = w) (hbits : vectorBoolNat xs = some m) :
    evalCast .bitCast (.int false w) (.vector .bool xs) =
      .ok (.scalar (.int false w m)) := by
  simp [evalCast, hlen, hbits]

/-! ## Public operational semantics -/

/-- Evaluate an expression. -/
def eval (p : Program) (o : ExternOracle) (fuel : Nat) (st : State) (e : Expr) : EvalRes :=
  (runTask p o fuel (.expr st e)).asEval

/-- Execute a statement. -/
def exec (p : Program) (o : ExternOracle) (fuel : Nat) (st : State) (s : Stmt) : Exit :=
  (runTask p o fuel (.stmt st s)).asExit

/-- Call a function by name. -/
def call (p : Program) (o : ExternOracle) (fuel : Nat) (fid : Nat)
    (args : List Val) (st : State) : RunRes :=
  (runTask p o fuel (.call fid args st)).asRun

/-- Dispatch through an exported symbol name. A missing export faults with
`missingExport`, and a present export invokes its target function on the same
program with export metadata cleared. This models value-level export dispatch;
the machine C ABI and linker lowering remain external. -/
def runExportFrom (p : Program) (o : ExternOracle) (fuel : Nat)
    (name : String) (args : List Val) (st : State) : RunRes :=
  match p.export? name with
  | none => .fault (.missingExport name)
  | some e => call p.withoutExports o fuel e.target args st

/-- The initial state of a program run. -/
def initialState : State :=
  { env := [], heap := Heap.empty, defers := [], nextAlloc := 0 }

/-- Run the entry function. -/
def runRaw (p : Program) (o : ExternOracle) (fuel : Nat) (args : List Val) : RunRes :=
  call p o fuel p.entry args initialState

end Zjson.Theory.ZigSubset
