/-
Comptime table initializers for the shipped Z0 table globals.

`token_end`, `hex_nibble` and `escape_table` are module-level arrays whose
initializers are `blk:` expressions, and the fused `pow10` table is a module-
level `[_]f64` array literal.  The runtime table model in `Encoded.lean` pins
their final `TableDecl` data; this module supplies the source-level comptime
initializer model and proves that executing the exact initializer slices yields
those recorded table values.

The initializer language is the restricted subset used by these shipped
literals: fixed-size arrays and their element stores, `@splat`, `undefined`,
array literals, integer, character and exact decimal float literals, `@intCast`,
range and array `for` loops, `while` with a continue expression, `switch` with
char-range arms, and a labelled `break :blk value`.  Arrays are represented as
immutable lists in an environment of typed bindings; stores replace one
element.  `undefined` cells are explicit and rejected if they survive to the
final `TableVal` conversion, so an initializer cannot claim a table value it
did not fill.  Exact decimal float literals convert to IEEE-754 binary64 bit
patterns by `parseExactFloatBits?`, and f64 table entries are carried as those
64-bit patterns.

The three `blk:` source slices are pinned in `Encoded.lean`
(`tokenEndFusedSourceText`, `hexNibbleFusedSourceText`,
`escapeTableDumpsSourceText`) and their `#guard`s and denotation theorems live
below.  The fused `pow10FusedSourceText` pin is in `Encoded.lean`, while its
recorded `pow10FusedTable`, parse `#guard`, and denotation theorem live in
`SourceFormsClosures.lean`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.JsonSurface.Syntax

/-! ## Types, values, expressions and statements -/

inductive CTy where
  | bool
  | u8
  | usize
  | f64
  | array (n : Nat) (elem : CTy)
deriving Repr, BEq, DecidableEq

inductive CVal where
  | undef
  | int (n : Nat)
  | bool (b : Bool)
  | f64 (bits : Nat)
  | array (xs : List CVal)
deriving Repr, BEq

/-- Whether a comptime value inhabits a declared type. -/
def CVal.fits (v : CVal) (ty : CTy) : Bool :=
  match v, ty with
  | .bool _, .bool => true
  | .int n, .u8 => decide (n < 2 ^ 8)
  | .int n, .usize => decide (n < 2 ^ 64)
  | .f64 bits, .f64 => decide (bits < 2 ^ 64)
  | .array xs, .array n elem =>
      decide (xs.length = n) && xs.all (fun x => x.fits elem)
  | .undef, _ => true
  | _, _ => false

def CVal.inferTy : CVal → CTy
  | .bool _ => .bool
  | .int n => if n < 2 ^ 8 then .u8 else .usize
  | .f64 _ => .f64
  | .array xs =>
      if !xs.isEmpty && xs.all (fun x => match x with | .f64 _ => true | _ => false) then
        .array xs.length .f64
      else
        let byteLike :=
          xs.all (fun x =>
            match x with
            | .int n => decide (n < 2 ^ 8)
            | .bool _ => true
            | _ => false)
        .array xs.length (if byteLike then .u8 else .usize)
  | .undef => .usize

/-- Fuel-indexed conversion of a completed comptime value to a table value,
refusing `undefined`. -/
def cValToTableValFuel : Nat → CVal → Option TableVal
  | 0, _ => none
  | f + 1, .undef => none
  | f + 1, .int n => some (.scalar n)
  | f + 1, .bool b => some (.scalar (if b then 1 else 0))
  | f + 1, .f64 bits => some (.scalar bits)
  | f + 1, .array xs =>
      let ys :=
        xs.foldr
          (fun x acc =>
            match cValToTableValFuel f x, acc with
            | some y, some zs => some (y :: zs)
            | _, _ => none)
          (some [])
      match ys with
      | some zs => some (.array zs)
      | none => none

/-- Convert a completed comptime value to a table value, refusing `undefined`. -/
def CVal.toTableVal? (v : CVal) : Option TableVal :=
  cValToTableValFuel 16 v

/-- A parser/initializer expression. -/
inductive CExpr where
  | int (n : Nat)
  | bool (b : Bool)
  | floatLit (bits : Nat)
  | str (bytes : List Nat)
  | var (name : String)
  | arrayLit (elemTy : Option CTy) (elems : List CExpr)
  | splat (e : CExpr)
  | undefined
  | index (base idx : CExpr)
  | len (e : CExpr)
  | bin (op : BinOp) (a b : CExpr)
  | intCast (e : CExpr)
  | switchRanges (scrut : CExpr) (arms : List (Nat × Nat × CExpr)) (dflt : CExpr)
deriving Repr, BEq

inductive CStmt where
  | skip
  | decl (mutable : Bool) (name : String) (ty : CTy) (init : CExpr)
  | assign (name : String) (rhs : CExpr)
  | addAssign (name : String) (rhs : CExpr)
  | storeIndex (name : String) (idx rhs : CExpr)
  | forRange (lo hi : CExpr) (x : String) (body : List CStmt)
  | forArray (arr : CExpr) (x : String) (body : List CStmt)
  | whileLoop (cond : CExpr) (cont : Option CStmt) (body : List CStmt)
  | breakBlk (label : String) (value : CExpr)
deriving Repr, BEq

inductive CItem where
  | constExpr (name : String) (ty : Option CTy) (e : CExpr)
  | constBlk (name : String) (ty : CTy) (body : List CStmt)
deriving Repr, BEq

/-! ## Environment and value operations -/

structure CBinding where
  name : String
  ty : CTy
  val : CVal
  mutable : Bool
deriving Repr, BEq

abbrev CEnv := List CBinding

private def envLookup (env : CEnv) (n : String) : Option CBinding :=
  env.find? (fun b => b.name == n)

private def envSet (env : CEnv) (n : String) (v : CVal) : CEnv :=
  env.map (fun b => if b.name == n then { b with val := v } else b)

/-- Keep each outer binding's updated value and discard inner declarations. -/
private def envRestore (outer inner : CEnv) : CEnv :=
  outer.map (fun b =>
    match envLookup inner b.name with
    | some ib => { b with val := ib.val }
    | none => b)

private def listSetAt : List CVal → Nat → CVal → Option (List CVal)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, i + 1, v =>
      match listSetAt xs i v with
      | some xs' => some (x :: xs')
      | none => none

private def evalBinC (op : BinOp) (a b : CVal) : Option CVal :=
  match op, a, b with
  | .eq, .int x, .int y => some (.bool (decide (x = y)))
  | .ne, .int x, .int y => some (.bool (decide (x ≠ y)))
  | .lt, .int x, .int y => some (.bool (decide (x < y)))
  | .le, .int x, .int y => some (.bool (decide (x ≤ y)))
  | .gt, .int x, .int y => some (.bool (decide (y < x)))
  | .ge, .int x, .int y => some (.bool (decide (y ≤ x)))
  | .and, .bool x, .bool y => some (.bool (x && y))
  | .or, .bool x, .bool y => some (.bool (x || y))
  | .add, .int x, .int y =>
      if x + y < 2 ^ 64 then some (.int (x + y)) else none
  | .sub, .int x, .int y =>
      if y ≤ x then some (.int (x - y)) else none
  | .mul, .int x, .int y =>
      if x * y < 2 ^ 64 then some (.int (x * y)) else none
  | .bitAnd, .int x, .int y => some (.int (x &&& y))
  | .bitOr, .int x, .int y => some (.int (x ||| y))
  | .shl, .int x, .int y =>
      if y < 64 then some (.int (x <<< y)) else none
  | .shr, .int x, .int y =>
      if y < 64 then some (.int (x >>> y)) else none
  | _, _, _ => none

/-! ## Expression evaluation -/

private def evalExpr (fuel : Nat) (env : CEnv) (expected : Option CTy)
    (e : CExpr) : Option CVal :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match e with
      | .int n => some (.int n)
      | .bool b => some (.bool b)
      | .floatLit bits => some (.f64 bits)
      | .str bytes => some (.array (bytes.map CVal.int))
      | .undefined =>
          match expected with
          | some (.array n _) => some (.array (List.replicate n .undef))
          | _ => some .undef
      | .var name => (envLookup env name).map (fun b => b.val)
      | .arrayLit elemTy elems =>
          let elemExpected : Option CTy :=
            match expected with
            | some (.array _ elem) => some elem
            | _ => elemTy
          let expLen : Option Nat :=
            match expected with
            | some (.array n _) => some n
            | _ => none
          match elemExpected with
          | none => none
          | some et =>
              match elems.mapM (fun x => evalExpr f env (some et) x) with
              | none => none
              | some vs =>
                  let lenOK :=
                    match expLen with
                    | some n => decide (vs.length = n)
                    | none => true
                  if vs.all (fun v => v.fits et) && lenOK then
                    some (.array vs)
                  else none
      | .splat a =>
          match expected with
          | some (.array n elem) =>
              match evalExpr f env (some elem) a with
              | some v => if v.fits elem then some (.array (List.replicate n v)) else none
              | none => none
          | _ => none
      | .index base idx =>
          match evalExpr f env none base, evalExpr f env none idx with
          | some (.array xs), some (.int i) => xs[i]?
          | _, _ => none
      | .len a =>
          match evalExpr f env none a with
          | some (.array xs) => some (.int xs.length)
          | _ => none
      | .bin op a b =>
          match evalExpr f env none a, evalExpr f env none b with
          | some va, some vb => evalBinC op va vb
          | _, _ => none
      | .intCast a =>
          match evalExpr f env none a with
          | some (.int n) =>
              match expected with
              | some ty => if (CVal.int n).fits ty then some (.int n) else none
              | none => some (.int n)
          | _ => none
      | .switchRanges scrut arms dflt =>
          match evalExpr f env none scrut with
          | some (.int n) =>
              match arms.find? (fun arm =>
                  match arm with
                  | (lo, hi, _) => decide (lo ≤ n ∧ n ≤ hi)) with
              | some (_, _, armE) => evalExpr f env expected armE
              | none => evalExpr f env expected dflt
          | _ => none

/-! ## Statement evaluation -/

inductive CFlow where
  | normal (env : CEnv)
  | broke (label : String) (val : CVal) (env : CEnv)
  | fault

inductive CTask where
  | stmts (env : CEnv) (ss : List CStmt)
  | stmt (env : CEnv) (s : CStmt)
  | forRange (env : CEnv) (x : String) (body : List CStmt) (k hi : Nat)
  | forArray (env : CEnv) (x : String) (body : List CStmt) (xs : List CVal)
  | whileLoop (env : CEnv) (cond : CExpr) (cont : Option CStmt) (body : List CStmt)

private def evalExprFuel : Nat := 64

private def evalTask (fuel : Nat) (task : CTask) : CFlow :=
  match fuel with
  | 0 => .fault
  | f + 1 =>
      match task with
      | .stmts env ss =>
          match ss with
          | [] => .normal env
          | s :: rest =>
              match evalTask f (.stmt env s) with
              | .normal env' => evalTask f (.stmts env' rest)
              | .broke l v env' => .broke l v env'
              | .fault => .fault
      | .stmt env s =>
          match s with
          | .skip => .normal env
          | .decl isMut name ty init =>
              match evalExpr evalExprFuel env (some ty) init with
              | some v =>
                  if v.fits ty then
                    .normal (CBinding.mk name ty v isMut :: env)
                  else .fault
              | none => .fault
          | .assign name rhs =>
              match envLookup env name with
              | none => .fault
              | some b =>
                  if !b.mutable then .fault
                  else
                    match evalExpr evalExprFuel env (some b.ty) rhs with
                    | some v =>
                        if v.fits b.ty then .normal (envSet env name v)
                        else .fault
                    | none => .fault
          | .addAssign name rhs =>
              match envLookup env name with
              | none => .fault
              | some b =>
                  if !b.mutable then .fault
                  else
                    match evalExpr evalExprFuel env none rhs with
                    | none => .fault
                    | some vr =>
                        match evalBinC .add b.val vr with
                        | some v =>
                            if v.fits b.ty then .normal (envSet env name v)
                            else .fault
                        | none => .fault
          | .storeIndex name idx rhs =>
              match envLookup env name with
              | none => .fault
              | some b =>
                  if !b.mutable then .fault
                  else
                    match b.ty, b.val with
                    | .array n elem, .array xs =>
                        match evalExpr evalExprFuel env none idx,
                            evalExpr evalExprFuel env (some elem) rhs with
                        | some (.int i), some v =>
                            if i < n && v.fits elem then
                              match listSetAt xs i v with
                              | some xs' => .normal (envSet env name (.array xs'))
                              | none => .fault
                            else .fault
                        | _, _ => .fault
                    | _, _ => .fault
          | .forRange lo hi x body =>
              match evalExpr evalExprFuel env none lo,
                  evalExpr evalExprFuel env none hi with
              | some (.int loN), some (.int hiN) =>
                  if loN ≤ hiN then
                    evalTask f (.forRange env x body loN hiN)
                  else .fault
              | _, _ => .fault
          | .forArray arr x body =>
              match evalExpr evalExprFuel env none arr with
              | some (.array xs) => evalTask f (.forArray env x body xs)
              | _ => .fault
          | .whileLoop cond cont body =>
              evalTask f (.whileLoop env cond cont body)
          | .breakBlk label e =>
              match evalExpr evalExprFuel env none e with
              | some v => .broke label v env
              | none => .fault
      | .forRange env x body k hi =>
          if k < hi then
            let inner := CBinding.mk x .usize (.int k) false :: env
            match evalTask f (.stmts inner body) with
            | .normal env1 =>
                evalTask f (.forRange (envRestore env env1) x body (k + 1) hi)
            | .broke l v env1 => .broke l v (envRestore env env1)
            | .fault => .fault
          else .normal env
      | .forArray env x body xs =>
          match xs with
          | [] => .normal env
          | v :: rest =>
              let inner := CBinding.mk x .usize v false :: env
              match evalTask f (.stmts inner body) with
              | .normal env1 =>
                  evalTask f (.forArray (envRestore env env1) x body rest)
              | .broke l v' env1 => .broke l v' (envRestore env env1)
              | .fault => .fault
      | .whileLoop env cond cont body =>
          match evalExpr evalExprFuel env none cond with
          | some (.bool true) =>
              match evalTask f (.stmts env body) with
              | .normal env1 =>
                  let r :=
                    match cont with
                    | some cs => evalTask f (.stmt env1 cs)
                    | none => .normal env1
                  match r with
                  | .normal env2 =>
                      evalTask f (.whileLoop (envRestore env env2) cond cont body)
                  | .broke l v env2 => .broke l v (envRestore env env2)
                  | .fault => .fault
              | .broke l v env1 => .broke l v (envRestore env env1)
              | .fault => .fault
          | some (.bool false) => .normal env
          | _ => .fault

private def evalFuel : Nat := 10000

/-- Evaluate one top-level const declaration.  A `blk:` initializer returns
through its `break :blk value` arm. -/
def evalItemVal (env : CEnv) (item : CItem) : Option CVal :=
  match item with
  | .constExpr _ ty? e =>
      match evalExpr evalExprFuel env ty? e with
      | some v =>
          match ty? with
          | some ty => if v.fits ty then some v else none
          | none => some v
      | none => none
  | .constBlk _ ty body =>
      match evalTask evalFuel (.stmts env body) with
      | .broke label v _ =>
          if label == "blk" && v.fits ty then some v else none
      | _ => none

/-- Evaluate a top-level const and add it to the context environment. -/
def evalItemBinding (env : CEnv) (item : CItem) : Option CEnv :=
  match item with
  | .constExpr name ty? _ =>
      match evalItemVal env item with
      | some v =>
          let ty :=
            match ty? with
            | some t => t
            | none => v.inferTy
          some (CBinding.mk name ty v false :: env)
      | none => none
  | .constBlk name ty _ =>
      match evalItemVal env item with
      | some v => some (CBinding.mk name ty v false :: env)
      | none => none

/-! ## Exact IEEE-754 binary64 literals -/

/-- Number of significant bits in a positive natural (zero for zero). -/
private def natBitLen (n : Nat) : Nat :=
  if n = 0 then 0 else natBitLen (n / 2) + 1
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by decide)

/-- The value of a nonempty decimal digit string. -/
private def parseDecDigits? (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else if cs.all (fun c => decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)) then
    some (cs.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)
  else none

/-- Split a decimal mantissa from its `e`/`E` exponent text. -/
private def splitAtExpAux (acc : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
      if decide (c = 'e') || decide (c = 'E') then
        some (acc.reverse, rest)
      else splitAtExpAux (c :: acc) rest

/-- Parse a nonnegative decimal exponent, with an optional `+`. -/
private def parseExponent? (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | c :: rest =>
      if decide (c = '+') then parseDecDigits? rest
      else parseDecDigits? cs

/-- The exact IEEE-754 binary64 bits of `mantissa * 10 ^ exp` when the value
is a normal positive number with at most a 53-bit significand and no rounding is
needed.  Source literals in the admitted table subset are exact decimal powers
of ten. -/
private def exactDecimalBits? (mantissa exp : Nat) : Option Nat :=
  if mantissa = 0 then some 0 else
  let p := mantissa * 5 ^ exp
  let l := natBitLen p
  if l = 0 || l > 53 then none else
  let b := (l - 1) + exp
  if b + 1023 ≥ 2047 then none else
  let frac := (p <<< (53 - l)) - 2 ^ 52
  some (((b + 1023) <<< 52) ||| frac)

/-- Convert a nonnegative integer-mantissa scientific float literal (such as
`1e22`, with `e`/`E` and an optional `+`) to its exact binary64 bit pattern. -/
private def parseExactFloatBits? (txt : String) : Option Nat :=
  match splitAtExpAux [] txt.toList with
  | none => none
  | some (mantCs, expCs) =>
      match parseDecDigits? mantCs, parseExponent? expCs with
      | some mant, some exp => exactDecimalBits? mant exp
      | _, _ => none

/-! ## Parser for the initializer subset -/

private def expectKind (k : TokenKind) (ts : List Tok) :
    Except String (List Tok) :=
  match ts with
  | t :: rest =>
      if t.kind == k then .ok rest
      else .error s!"expected {k.text}, got {t.kind.text}"
  | [] => .error s!"expected {k.text}, got end of input"

private def expectIdent (ts : List Tok) : Except String (String × List Tok) :=
  match ts with
  | t :: rest =>
      match t.kind with
      | .ident n => .ok (n, rest)
      | k => .error s!"expected identifier, got {k.text}"
  | [] => .error "expected identifier, got end of input"

private def expectIntVal (ts : List Tok) : Except String (Nat × List Tok) :=
  match ts with
  | t :: rest =>
      match t.kind with
      | .intLit v => .ok (v, rest)
      | k => .error s!"expected integer literal, got {k.text}"
  | [] => .error "expected integer literal, got end of input"

private def expectCharVal (ts : List Tok) : Except String (Nat × List Tok) :=
  match ts with
  | t :: rest =>
      match t.kind with
      | .charLit txt =>
          match decodeCharLit txt with
          | some n => .ok (n, rest)
          | none => .error s!"bad char literal {txt}"
      | k => .error s!"expected char literal, got {k.text}"
  | [] => .error "expected char literal, got end of input"

private def expectStringVal (ts : List Tok) : Except String (String × List Tok) :=
  match ts with
  | t :: rest =>
      match t.kind with
      | .stringLit txt => .ok (txt, rest)
      | k => .error s!"expected string literal, got {k.text}"
  | [] => .error "expected string literal, got end of input"

private def parseSwitchPatAtom (ts : List Tok) : Except String (Nat × List Tok) :=
  match ts with
  | t :: rest =>
      match t.kind with
      | .charLit txt =>
          match decodeCharLit txt with
          | some n => .ok (n, rest)
          | none => .error s!"bad switch char literal {txt}"
      | .intLit v => .ok (v, rest)
      | k => .error s!"expected switch pattern, got {k.text}"
  | [] => .error "expected switch pattern, got end of input"

private def binInfo (k : TokenKind) : Option (BinOp × Nat) :=
  if k == .kwOr then some (.or, 1)
  else if k == .kwAnd then some (.and, 2)
  else if k == .eqEq then some (.eq, 3)
  else if k == .neq then some (.ne, 3)
  else if k == .lt then some (.lt, 3)
  else if k == .le then some (.le, 3)
  else if k == .gt then some (.gt, 3)
  else if k == .ge then some (.ge, 3)
  else if k == .pipe then some (.bitOr, 4)
  else if k == .amp then some (.bitAnd, 5)
  else if k == .shl then some (.shl, 6)
  else if k == .shr then some (.shr, 6)
  else if k == .plus then some (.add, 7)
  else if k == .minus then some (.sub, 7)
  else if k == .star then some (.mul, 8)
  else none

private def stringBytes (s : String) : List Nat :=
  s.toList.map Char.toNat

mutual

partial def parseCTy (ts : List Tok) : Except String (CTy × List Tok) :=
  match ts with
  | t :: rest =>
      match t.kind with
      | .lbracket =>
          match expectIntVal rest with
          | .error msg => .error msg
          | .ok (n, rest1) =>
              match expectKind .rbracket rest1 with
              | .error msg => .error msg
              | .ok rest2 =>
                  match parseCTy rest2 with
                  | .error msg => .error msg
                  | .ok (elem, rest3) => .ok (.array n elem, rest3)
      | .ident "u8" => .ok (.u8, rest)
      | .ident "usize" => .ok (.usize, rest)
      | .ident "bool" => .ok (.bool, rest)
      | .ident "f64" => .ok (.f64, rest)
      | k => .error s!"unsupported initializer type {k.text}"
  | [] => .error "expected initializer type, got end of input"

partial def parseCItem (ts : List Tok) : Except String (CItem × List Tok) :=
  match expectKind .kwConst ts with
  | .error msg => .error msg
  | .ok ts1 =>
      match expectIdent ts1 with
      | .error msg => .error msg
      | .ok (name, ts2) =>
          let tyStep : Except String (Option CTy × List Tok) :=
            match ts2 with
            | t :: rest =>
                if t.kind == .colon then
                  match parseCTy rest with
                  | .error msg => .error msg
                  | .ok (ty, r) => .ok (some ty, r)
                else .ok (none, ts2)
            | [] => .ok (none, ts2)
          match tyStep with
          | .error msg => .error msg
          | .ok (ty?, ts3) =>
              match expectKind .eq ts3 with
              | .error msg => .error msg
              | .ok ts4 =>
                  match ts4 with
                  | t :: rest =>
                      if t.kind == .ident "blk" then
                        match expectKind .colon rest with
                        | .error msg => .error msg
                        | .ok r1 =>
                            match expectKind .lbrace r1 with
                            | .error msg => .error msg
                            | .ok r2 =>
                                match parseCStmts [] r2 with
                                | .error msg => .error msg
                                | .ok (body, r3) =>
                                    match expectKind .rbrace r3 with
                                    | .error msg => .error msg
                                    | .ok r4 =>
                                        match expectKind .semi r4 with
                                        | .error msg => .error msg
                                        | .ok r5 =>
                                            match ty? with
                                            | some ty =>
                                                .ok (.constBlk name ty body, r5)
                                            | none =>
                                                .error "blk initializer needs a type"
                      else
                        match parseCExpr 0 ts4 with
                        | .error msg => .error msg
                        | .ok (e, r1) =>
                            match expectKind .semi r1 with
                            | .error msg => .error msg
                            | .ok r2 => .ok (.constExpr name ty? e, r2)
                  | [] => .error "expected initializer expression"

partial def parseCStmts (acc : List CStmt) (ts : List Tok) :
    Except String (List CStmt × List Tok) :=
  match ts with
  | t :: _ =>
      if t.kind == .rbrace then .ok (acc.reverse, ts)
      else
        match parseCStmt ts with
        | .error msg => .error msg
        | .ok (s, rest) => parseCStmts (s :: acc) rest
  | [] => .error "expected '}'"

partial def parseCBranch (ts : List Tok) : Except String (List CStmt × List Tok) :=
  match ts with
  | t :: rest =>
      if t.kind == .lbrace then
        match parseCStmts [] rest with
        | .error msg => .error msg
        | .ok (ss, r1) =>
            match expectKind .rbrace r1 with
            | .error msg => .error msg
            | .ok r2 => .ok (ss, r2)
      else
        match parseCStmt ts with
        | .error msg => .error msg
        | .ok (s, rest') => .ok ([s], rest')
  | [] => .error "expected branch"

partial def parseCStmt (ts : List Tok) : Except String (CStmt × List Tok) :=
  match ts with
  | t :: rest =>
      match t.kind with
      | .kwConst =>
          match expectIdent rest with
          | .error msg => .error msg
          | .ok (name, r1) =>
              match r1 with
              | u :: r2 =>
                  if u.kind == .colon then
                    match parseCTy r2 with
                    | .error msg => .error msg
                    | .ok (ty, r3) =>
                        match expectKind .eq r3 with
                        | .error msg => .error msg
                        | .ok r4 =>
                            match parseCExpr 0 r4 with
                            | .error msg => .error msg
                            | .ok (init, r5) =>
                                match expectKind .semi r5 with
                                | .error msg => .error msg
                                | .ok r6 => .ok (.decl false name ty init, r6)
                  else .error "const declaration needs a type"
              | [] => .error "const declaration needs a type"
      | .kwVar =>
          match expectIdent rest with
          | .error msg => .error msg
          | .ok (name, r1) =>
              match r1 with
              | u :: r2 =>
                  if u.kind == .colon then
                    match parseCTy r2 with
                    | .error msg => .error msg
                    | .ok (ty, r3) =>
                        match expectKind .eq r3 with
                        | .error msg => .error msg
                        | .ok r4 =>
                            match parseCExpr 0 r4 with
                            | .error msg => .error msg
                            | .ok (init, r5) =>
                                match expectKind .semi r5 with
                                | .error msg => .error msg
                                | .ok r6 => .ok (.decl true name ty init, r6)
                  else .error "var declaration needs a type"
              | [] => .error "var declaration needs a type"
      | .kwWhile =>
          match expectKind .lparen rest with
          | .error msg => .error msg
          | .ok r1 =>
              match parseCExpr 0 r1 with
              | .error msg => .error msg
              | .ok (cond, r2) =>
                  match expectKind .rparen r2 with
                  | .error msg => .error msg
                  | .ok r3 =>
                      let contStep : Except String (Option CStmt × List Tok) :=
                        match r3 with
                        | u :: r4 =>
                            if u.kind == .colon then
                              match expectKind .lparen r4 with
                              | .error msg => .error msg
                              | .ok r5 =>
                                  match parseCExpr 0 r5 with
                                  | .error msg => .error msg
                                  | .ok (lhsE, r6) =>
                                      match expectKind .plusEq r6 with
                                      | .error msg => .error msg
                                      | .ok r7 =>
                                          match parseCExpr 0 r7 with
                                          | .error msg => .error msg
                                          | .ok (rhs, r8) =>
                                              match expectKind .rparen r8 with
                                              | .error msg => .error msg
                                              | .ok r9 =>
                                                  match lhsE with
                                                  | .var name =>
                                                      .ok (some (.addAssign name rhs), r9)
                                                  | _ => .error "while continue target must be a local"
                            else .ok (none, r3)
                        | [] => .ok (none, r3)
                      match contStep with
                      | .error msg => .error msg
                      | .ok (cont, r4) =>
                          match parseCBranch r4 with
                          | .error msg => .error msg
                          | .ok (body, r5) => .ok (.whileLoop cond cont body, r5)
      | .ident "for" =>
          match expectKind .lparen rest with
          | .error msg => .error msg
          | .ok r1 =>
              match parseCExpr 0 r1 with
              | .error msg => .error msg
              | .ok (first, r2) =>
                  match r2 with
                  | u :: r3 =>
                      if u.kind == .dotDot then
                        match parseCExpr 0 r3 with
                        | .error msg => .error msg
                        | .ok (second, r4) =>
                            match expectKind .rparen r4 with
                            | .error msg => .error msg
                            | .ok r5 =>
                                match expectKind .pipe r5 with
                                | .error msg => .error msg
                                | .ok r6 =>
                                    match expectIdent r6 with
                                    | .error msg => .error msg
                                    | .ok (name, r7) =>
                                        match expectKind .pipe r7 with
                                        | .error msg => .error msg
                                        | .ok r8 =>
                                            match parseCBranch r8 with
                                            | .error msg => .error msg
                                            | .ok (body, r9) =>
                                                .ok (.forRange first second name body, r9)
                      else
                        match expectKind .rparen r2 with
                        | .error msg => .error msg
                        | .ok r4 =>
                            match expectKind .pipe r4 with
                            | .error msg => .error msg
                            | .ok r5 =>
                                match expectIdent r5 with
                                | .error msg => .error msg
                                | .ok (name, r6) =>
                                    match expectKind .pipe r6 with
                                    | .error msg => .error msg
                                    | .ok r7 =>
                                        match parseCBranch r7 with
                                        | .error msg => .error msg
                                        | .ok (body, r8) =>
                                            .ok (.forArray first name body, r8)
                  | [] => .error "expected for header end"
      | .ident "break" =>
          match expectKind .colon rest with
          | .error msg => .error msg
          | .ok r1 =>
              match expectIdent r1 with
              | .error msg => .error msg
              | .ok (label, r2) =>
                  match parseCExpr 0 r2 with
                  | .error msg => .error msg
                  | .ok (value, r3) =>
                      match expectKind .semi r3 with
                      | .error msg => .error msg
                      | .ok r4 => .ok (.breakBlk label value, r4)
      | .ident name =>
          match rest with
          | u :: r1 =>
              match u.kind with
              | .lbracket =>
                  match parseCExpr 0 r1 with
                  | .error msg => .error msg
                  | .ok (idx, r2) =>
                      match expectKind .rbracket r2 with
                      | .error msg => .error msg
                      | .ok r3 =>
                          match expectKind .eq r3 with
                          | .error msg => .error msg
                          | .ok r4 =>
                              match parseCExpr 0 r4 with
                              | .error msg => .error msg
                              | .ok (rhs, r5) =>
                                  match expectKind .semi r5 with
                                  | .error msg => .error msg
                                  | .ok r6 => .ok (.storeIndex name idx rhs, r6)
              | .plusEq =>
                  match parseCExpr 0 r1 with
                  | .error msg => .error msg
                  | .ok (rhs, r2) =>
                      match expectKind .semi r2 with
                      | .error msg => .error msg
                      | .ok r3 => .ok (.addAssign name rhs, r3)
              | .eq =>
                  match parseCExpr 0 r1 with
                  | .error msg => .error msg
                  | .ok (rhs, r2) =>
                      match expectKind .semi r2 with
                      | .error msg => .error msg
                      | .ok r3 => .ok (.assign name rhs, r3)
              | _ => .error "unsupported statement"
          | [] => .error "unsupported statement"
      | _ => .error s!"unsupported initializer statement {t.kind.text}"
  | [] => .error "expected statement, got end of input"

partial def parseCExpr (minPrec : Nat) (ts : List Tok) :
    Except String (CExpr × List Tok) :=
  match parseCUnary ts with
  | .error msg => .error msg
  | .ok (lhs, r1) => parseCExprLoop minPrec lhs r1

partial def parseCExprLoop (minPrec : Nat) (lhs : CExpr) (ts : List Tok) :
    Except String (CExpr × List Tok) :=
  match ts with
  | [] => .ok (lhs, [])
  | t :: rest =>
      match binInfo t.kind with
      | some (op, prec) =>
          if minPrec ≤ prec then
            match parseCExpr (prec + 1) rest with
            | .error msg => .error msg
            | .ok (rhs, r2) => parseCExprLoop minPrec (.bin op lhs rhs) r2
          else .ok (lhs, ts)
      | none => .ok (lhs, ts)

partial def parseCUnary (ts : List Tok) : Except String (CExpr × List Tok) :=
  match ts with
  | t :: rest =>
      match t.kind with
      | .minus =>
          match parseCUnary rest with
          | .error msg => .error msg
          | .ok (e, r) => .ok (.bin .sub (.int 0) e, r)
      | .tilde =>
          match parseCUnary rest with
          | .error msg => .error msg
          | .ok (e, r) => .ok (.bin .sub (.int 0) e, r)
      | _ => parseCPostfix ts
  | [] => .error "expected expression"

partial def parseCPostfix (ts : List Tok) : Except String (CExpr × List Tok) :=
  match parseCPrimary ts with
  | .error msg => .error msg
  | .ok (e, rest) => parseCPostfixLoop e rest

partial def parseCPostfixLoop (e : CExpr) (ts : List Tok) :
    Except String (CExpr × List Tok) :=
  match ts with
  | t :: rest =>
      match t.kind with
      | .lbracket =>
          match parseCExpr 0 rest with
          | .error msg => .error msg
          | .ok (idx, r1) =>
              match expectKind .rbracket r1 with
              | .error msg => .error msg
              | .ok r2 => parseCPostfixLoop (.index e idx) r2
      | .dot =>
          match rest with
          | u :: r1 =>
              match u.kind with
              | .ident "len" => parseCPostfixLoop (.len e) r1
              | _ => .error "unsupported field access in initializer"
          | [] => .error "expected field name"
      | _ => .ok (e, ts)
  | [] => .ok (e, [])

partial def parseCExprList (acc : List CExpr) (ts : List Tok) :
    Except String (List CExpr × List Tok) :=
  match ts with
  | t :: _ =>
      if t.kind == .rbrace then .ok (acc.reverse, ts)
      else
        match parseCExpr 0 ts with
        | .error msg => .error msg
        | .ok (e, r1) =>
            match r1 with
            | u :: r2 =>
                if u.kind == .comma then parseCExprList (e :: acc) r2
                else .ok ((e :: acc).reverse, r1)
            | [] => .error "unterminated array literal"
  | [] => .error "unterminated array literal"

partial def parseCSwitchArms (acc : List (Nat × Nat × CExpr))
    (dflt? : Option CExpr) (ts : List Tok) :
    Except String (List (Nat × Nat × CExpr) × Option CExpr × List Tok) :=
  match ts with
  | t :: rest =>
      if t.kind == .rbrace then .ok (acc.reverse, dflt?, ts)
      else if t.kind == .kwElse then
        match expectKind .arrow rest with
        | .error msg => .error msg
        | .ok r1 =>
            match parseCExpr 0 r1 with
            | .error msg => .error msg
            | .ok (e, r2) =>
                let r3 :=
                  match r2 with
                  | u :: r => if u.kind == .comma then r else r2
                  | [] => r2
                parseCSwitchArms acc (some e) r3
      else
        match parseSwitchPatAtom ts with
        | .error msg => .error msg
        | .ok (lo, r1) =>
            let hiStep : Except String (Nat × List Tok) :=
              match r1 with
              | u :: r =>
                  if u.kind == .dotDotDot then parseSwitchPatAtom r
                  else .ok (lo, r1)
              | [] => .ok (lo, r1)
            match hiStep with
            | .error msg => .error msg
            | .ok (hi, r2) =>
                match expectKind .arrow r2 with
                | .error msg => .error msg
                | .ok r3 =>
                    match parseCExpr 0 r3 with
                    | .error msg => .error msg
                    | .ok (e, r4) =>
                        let r5 :=
                          match r4 with
                          | u :: r => if u.kind == .comma then r else r4
                          | [] => r4
                        parseCSwitchArms ((lo, hi, e) :: acc) dflt? r5
  | [] => .error "unterminated switch"

partial def parseCSwitchExpr (ts : List Tok) : Except String (CExpr × List Tok) :=
  match expectKind .lparen ts with
  | .error msg => .error msg
  | .ok r1 =>
      match parseCExpr 0 r1 with
      | .error msg => .error msg
      | .ok (scrut, r2) =>
          match expectKind .rparen r2 with
          | .error msg => .error msg
          | .ok r3 =>
              match expectKind .lbrace r3 with
              | .error msg => .error msg
              | .ok r4 =>
                  match parseCSwitchArms [] none r4 with
                  | .error msg => .error msg
                  | .ok (arms, dflt?, r5) =>
                      match expectKind .rbrace r5 with
                      | .error msg => .error msg
                      | .ok r6 =>
                          match dflt? with
                          | some d => .ok (.switchRanges scrut arms d, r6)
                          | none => .error "switch needs an else arm"

partial def parseCPrimary (ts : List Tok) : Except String (CExpr × List Tok) :=
  match ts with
  | t :: rest =>
      match t.kind with
      | .intLit v => .ok (.int v, rest)
      | .floatLit txt =>
          match parseExactFloatBits? txt with
          | some bits => .ok (.floatLit bits, rest)
          | none => .error s!"unsupported float literal {txt}"
      | .charLit txt =>
          match decodeCharLit txt with
          | some n => .ok (.int n, rest)
          | none => .error s!"bad char literal {txt}"
      | .stringLit txt => .ok (.str (stringBytes txt), rest)
      | .kwTrue => .ok (.bool true, rest)
      | .kwFalse => .ok (.bool false, rest)
      | .kwUndefined => .ok (.undefined, rest)
      | .builtin "splat" =>
          match expectKind .lparen rest with
          | .error msg => .error msg
          | .ok r1 =>
              match parseCExpr 0 r1 with
              | .error msg => .error msg
              | .ok (e, r2) =>
                  match expectKind .rparen r2 with
                  | .error msg => .error msg
                  | .ok r3 => .ok (.splat e, r3)
      | .builtin "intCast" =>
          match expectKind .lparen rest with
          | .error msg => .error msg
          | .ok r1 =>
              match parseCExpr 0 r1 with
              | .error msg => .error msg
              | .ok (e, r2) =>
                  match expectKind .rparen r2 with
                  | .error msg => .error msg
                  | .ok r3 => .ok (.intCast e, r3)
      | .ident "switch" => parseCSwitchExpr rest
      | .ident n => .ok (.var n, rest)
      | .lbracket =>
          match expectIdent rest with
          | .error msg => .error msg
          | .ok (under, r1) =>
              if under != "_" then .error "array literal type must use [_]"
              else
                match expectKind .rbracket r1 with
                | .error msg => .error msg
                | .ok r2 =>
                    match parseCTy r2 with
                    | .error msg => .error msg
                    | .ok (ty, r3) =>
                        match expectKind .lbrace r3 with
                        | .error msg => .error msg
                        | .ok r4 =>
                            match parseCExprList [] r4 with
                            | .error msg => .error msg
                            | .ok (elems, r5) =>
                                match expectKind .rbrace r5 with
                                | .error msg => .error msg
                                | .ok r6 => .ok (.arrayLit (some ty) elems, r6)
      | .dot =>
          match expectKind .lbrace rest with
          | .error msg => .error msg
          | .ok r1 =>
              match parseCExprList [] r1 with
              | .error msg => .error msg
              | .ok (elems, r2) =>
                  match expectKind .rbrace r2 with
                  | .error msg => .error msg
                  | .ok r3 => .ok (.arrayLit none elems, r3)
      | .lparen =>
          match parseCExpr 0 rest with
          | .error msg => .error msg
          | .ok (e, r1) =>
              match expectKind .rparen r1 with
              | .error msg => .error msg
              | .ok r2 => .ok (e, r2)
      | k => .error s!"unsupported initializer expression {k.text}"
  | [] => .error "expected expression, got end of input"

end

/-- Parse one pinned top-level const initializer slice, requiring the whole
input to be consumed. -/
def parseCItemSourceE (src : String) : Except String CItem :=
  match Lexer.lexExt src with
  | .error e => .error s!"lex error: {e.describe}"
  | .ok toks =>
      match parseCItem toks.toList with
      | .error msg => .error msg
      | .ok (item, rest) =>
          if rest.isEmpty then .ok item
          else .error s!"trailing tokens: {rest.length}"

def parseCItemSource (src : String) : Option CItem :=
  match parseCItemSourceE src with
  | .error _ => none
  | .ok item => some item

/-! ## Recorded initializer ASTs and source-link guards -/

private def intE (n : Nat) : CExpr := .int n
private def varE (n : String) : CExpr := .var n
private def binE (op : BinOp) (a b : CExpr) : CExpr := .bin op a b

def tokenEndInitItem : CItem :=
  .constBlk "token_end" (.array 256 .bool)
    [ .decl true "t" (.array 256 .bool) (.splat (.bool false)),
      .forArray
        (.arrayLit (some .u8)
          [ intE 0x20, intE 0x09, intE 0x0A, intE 0x0D,
            intE 0x7B, intE 0x7D, intE 0x5B, intE 0x5D,
            intE 0x2C, intE 0x3A, intE 0x22 ])
        "c"
        [.storeIndex "t" (varE "c") (.bool true)],
      .breakBlk "blk" (varE "t") ]

def hexNibbleInitItem : CItem :=
  .constBlk "hex_nibble" (.array 256 .u8)
    [ .decl true "t" (.array 256 .u8) (.splat (intE 0xFF)),
      .decl true "c" .usize (intE 0),
      .whileLoop
        (binE .lt (varE "c") (intE 256))
        (some (.addAssign "c" (intE 1)))
        [ .decl false "b" .u8 (.intCast (varE "c")),
          .storeIndex "t" (varE "c")
            (.switchRanges (varE "b")
              [ (0x30, 0x39, binE .sub (varE "b") (intE 0x30)),
                (0x61, 0x66,
                  binE .add (binE .sub (varE "b") (intE 0x61)) (intE 10)),
                (0x41, 0x46,
                  binE .add (binE .sub (varE "b") (intE 0x41)) (intE 10)) ]
              (intE 0xFF)) ],
      .breakBlk "blk" (varE "t") ]

def hexConstInitItem : CItem :=
  .constExpr "hex" none (.str (stringBytes "0123456789abcdef"))

def hexConstValue : CVal :=
  .array ("0123456789abcdef".toList.map fun c => CVal.int c.toNat)

def hexConstBinding : CEnv :=
  [CBinding.mk "hex" (.array 16 .u8) hexConstValue false]

private def row8 (a b c d e f g h : Nat) : CExpr :=
  .arrayLit none [intE a, intE b, intE c, intE d, intE e, intE f, intE g, intE h]

def escapeTableInitItem : CItem :=
  .constBlk "escape_table" (.array 256 (.array 8 .u8))
    [ .decl true "table" (.array 256 (.array 8 .u8)) .undefined,
      .forRange (intE 0) (intE 256) "i"
        [ .storeIndex "table" (varE "i")
            (row8 0 0 0 0 0 0 0 0) ],
      .forRange (intE 0) (intE 0x20) "i"
        [ .storeIndex "table" (varE "i")
            (.arrayLit none
              [ intE 0x5C, intE 0x75, intE 0x30, intE 0x30,
                .index (varE "hex") (binE .shr (varE "i") (intE 4)),
                .index (varE "hex") (binE .bitAnd (varE "i") (intE 0xf)),
                intE 0, intE 6 ]) ],
      .storeIndex "table" (intE 0x22) (row8 0x5C 0x22 0 0 0 0 0 2),
      .storeIndex "table" (intE 0x5C) (row8 0x5C 0x5C 0 0 0 0 0 2),
      .storeIndex "table" (intE 0x08) (row8 0x5C 0x62 0 0 0 0 0 2),
      .storeIndex "table" (intE 0x09) (row8 0x5C 0x74 0 0 0 0 0 2),
      .storeIndex "table" (intE 0x0A) (row8 0x5C 0x6E 0 0 0 0 0 2),
      .storeIndex "table" (intE 0x0C) (row8 0x5C 0x66 0 0 0 0 0 2),
      .storeIndex "table" (intE 0x0D) (row8 0x5C 0x72 0 0 0 0 0 2),
      .breakBlk "blk" (varE "table") ]

/-- The source text of the `hex` string constant read by `escape_table`. -/
def hexConstSourceText : String :=
  "const hex = \"0123456789abcdef\";"

#guard parseCItemSource tokenEndFusedSourceText == some tokenEndInitItem
#guard parseCItemSource hexNibbleFusedSourceText == some hexNibbleInitItem
#guard parseCItemSource escapeTableDumpsSourceText == some escapeTableInitItem
#guard parseCItemSource hexConstSourceText == some hexConstInitItem

#eval do
  let dumps ← IO.FS.readFile "python/src/zigolean_dumps.zig"
  if (dumps.splitOn hexConstSourceText).length ≤ 1 then
    throw (IO.userError "ComptimeTables: hex source declaration missing")
/-! ## Kernel-checked source-initializer denotations -/

theorem hexConst_source_init_denotation :
    evalItemBinding [] hexConstInitItem = some hexConstBinding := by
  rfl

theorem tokenEnd_source_init_denotation :
    (evalItemVal [] tokenEndInitItem).bind CVal.toTableVal? =
      some tokenEndTable.value := by
  rfl

theorem hexNibble_source_init_denotation :
    (evalItemVal [] hexNibbleInitItem).bind CVal.toTableVal? =
      some hexNibbleTable.value := by
  rfl

theorem escapeTable_source_init_denotation :
    (evalItemVal hexConstBinding escapeTableInitItem).bind CVal.toTableVal? =
      some escapeTable.value := by
  rfl

#print axioms evalItemVal
#print axioms tokenEnd_source_init_denotation
#print axioms hexNibble_source_init_denotation
#print axioms escapeTable_source_init_denotation
#print axioms hexConst_source_init_denotation

end Zjson.Theory.ZigSubset.SourceClosure
