/-
Source closure of the shipped `keyFloatText` parse of the scientific exponent
(`python/src/zigolean_dumps.zig:285`):

    const exp = std.fmt.parseInt(i32, sci[e_pos + 1 ..], 10) catch return error.NoMemory;

The exact line is embedded in a synthetic harness binding the scientific text
slice and the exponent separator index.  The source encoder lowers the
base-10 `i32` `std.fmt.parseInt` call to the internal Z0 `parseIntI32` builtin
and the `catch return error.NoMemory` initializer to an error-union switch
that returns `error.NoMemory` on `InvalidCharacter`/`Overflow` and binds the
parsed signed 32-bit bit pattern otherwise.  The recorded program is proved
well formed and its denotation is proved for readable heap slices, with
concrete witnesses for positive, negative, minimum, underscore, overflow and
invalid-character inputs.

The remaining float forms (`std.fmt.float.render`, `@floatFromInt` and the
scientific renderer) stay on the Z0 wall manifest.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.ErrorSets

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (SliceDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def parseIntSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Exact source pin -/

def keyFloatTextParseIntSourceText : String :=
  "    const exp = std.fmt.parseInt(i32, sci[e_pos + 1 ..], 10) catch return error.NoMemory;\n"

def keyFloatTextParseIntSha256 : String :=
  "296ee8de9ecb3a2f699938ca2b69117562d5c2fbeca1e7152f8e832e17e057b4"

def parseIntPins : List SourcePin :=
  [⟨"keyFloatText parseInt", "python/src/zigolean_dumps.zig", 285, 285,
    keyFloatTextParseIntSourceText, keyFloatTextParseIntSha256⟩]

private def parseIntDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem parseIntPins_count : parseIntPins.length = 1 := by
  decide

theorem parseIntPins_digests :
    parseIntPins.all (fun p => parseIntDigestShape p.sha256) = true := by
  decide

#eval do
  for p in parseIntPins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError s!"StdFmtParseInt source pin missing: {p.symbol} in {p.path}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError s!"StdFmtParseInt source pin line mismatch: {p.symbol} in {p.path}: expected {p.startLine}-{p.endLine}")
  IO.println s!"StdFmtParseInt source pins: {parseIntPins.length} slices, all occur verbatim at their recorded line ranges"

/-! ## Harness, types and recorded Z0 program -/

def parseIntHarnessText : String :=
  "fn __fragment(sci: []const u8, e_pos: usize) EncodeError!i32 {\n" ++
  keyFloatTextParseIntSourceText ++
  "    return exp;\n}\n"

def parseIntEncodeErrorTy : Ty := .errorUnion (List.range 12) .unit

def parseIntRetTy : Ty := .errorUnion (List.range 12) Ty.i32

def parseIntSliceTy : Ty := .slice true Ty.u8

/-- The source slice expression `sci[e_pos + 1 ..]`. -/
private def parseIntSliceExpr : Expr :=
  .builtin s100 parseIntSliceTy .sliceToEnd
    [ .local s100 0 parseIntSliceTy,
      .binop s100 Ty.usize .add (.local s100 1 Ty.usize)
        (.intLit s100 Ty.usize 1) ]

/-- The lowered `std.fmt.parseInt(i32, sci[e_pos + 1 ..], 10)`. -/
private def parseIntInnerExpr : Expr :=
  .builtin s100 parseIntErrorTy .parseIntI32 [parseIntSliceExpr]

/-- One error arm of the catch-return lowering: `InvalidCharacter` and
`Overflow` both return `error.NoMemory` (EncodeError code 0). -/
private def parseIntErrArm (code : Nat) : Pat × Stmt :=
  (Pat.errorName code,
   .decl s100 .const 3 parseIntErrorTy
     (.errLit s100 parseIntErrorTy code)
     (.ret s100 (.errLit s100 parseIntRetTy 0)))

/-- The successful payload path binds `exp` to local 4 and returns it. -/
private def parseIntSuccessBody : Stmt :=
  .tryStmt s100 (.local s100 2 parseIntErrorTy) 4
    (.ret s100 (.local s100 4 Ty.i32))

private def parseIntBody : Stmt :=
  .decl s100 .const 2 parseIntErrorTy parseIntInnerExpr
    (.switchStmt s100 (.local s100 2 parseIntErrorTy)
      (parseIntErrorCodes.map parseIntErrArm)
      (some parseIntSuccessBody))

def parseIntFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, parseIntSliceTy⟩, ⟨s100, 1, Ty.usize⟩]
    ret := parseIntRetTy
    body := parseIntBody }

def parseIntProgram : Program :=
  { funcs := [parseIntFunc],
    externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

private def parseIntCtx : EncCtx :=
  { types := [("EncodeError", parseIntEncodeErrorTy)],
    errorNames := encodeErrorMembers,
    spans := parseIntSpans }

#guard (match encodeSourceExt? parseIntCtx parseIntHarnessText with
  | some p =>
      p.funcs == [parseIntFunc] &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.entry == parseIntProgram.entry &&
        p.layout == parseIntProgram.layout &&
        p.globals == parseIntProgram.globals &&
        p.tables == parseIntProgram.tables
  | none => false)

theorem parseIntProgram_wf : parseIntProgram.wf = true := by
  decide

/-! ## Pure parser facts -/

theorem parseIntI32DecDigits_bound (neg : Bool) (acc : Nat) (bs : List UInt8)
    (hacc : acc ≤ (if neg then 2 ^ 31 else 2 ^ 31 - 1)) :
    (match parseIntI32DecDigits neg acc bs with
     | .ok m => m ≤ (if neg then 2 ^ 31 else 2 ^ 31 - 1)
     | .error _ => True) := by
  induction bs generalizing acc with
  | nil => simp [parseIntI32DecDigits, hacc]
  | cons c rest ih =>
      unfold parseIntI32DecDigits
      by_cases hc : c.toNat = 0x5F
      · simp [hc, ih acc hacc]
      · simp only [hc, ↓reduceIte]
        cases hd : decimalDigitValue10? c with
        | none => simp
        | some d =>
            by_cases hle : (if acc = 0 then d else acc * 10 + d) ≤
                (if neg then 2 ^ 31 else 2 ^ 31 - 1)
            · simp [hle, ih _ hle]
            · simp [hle]

theorem parseIntI32DecDigits_error_cases {neg : Bool} {acc : Nat}
    {bs : List UInt8} {code : Nat}
    (h : parseIntI32DecDigits neg acc bs = .error code) :
    code = parseIntInvalidCharacterCode ∨ code = parseIntOverflowCode := by
  induction bs generalizing acc with
  | nil => simp [parseIntI32DecDigits] at h
  | cons c rest ih =>
      unfold parseIntI32DecDigits at h
      by_cases hc : c.toNat = 0x5F
      · simp [hc] at h
        exact ih h
      · simp only [hc, ↓reduceIte] at h
        cases hd : decimalDigitValue10? c with
        | none =>
            simp [hd] at h
            exact Or.inl h.symm
        | some d =>
            simp only [hd] at h
            by_cases hle : (if acc = 0 then d else acc * 10 + d) ≤
                (if neg then 2 ^ 31 else 2 ^ 31 - 1)
            · simp [hle] at h
              exact ih h
            · simp [hle] at h
              exact Or.inr h.symm

theorem parseIntI32DecBody_bits_lt (neg : Bool) (tail : List UInt8) {n : Nat}
    (h : parseIntI32DecBody neg tail = .ok n) : n < 2 ^ 32 := by
  cases tail with
  | nil => simp [parseIntI32DecBody] at h
  | cons t ts =>
      simp only [parseIntI32DecBody] at h
      by_cases hbad : t = 95 ∨ ts.getLast?.getD t = 95
      · simp [hbad] at h
      · simp [hbad] at h
        cases hd : parseIntI32DecDigits neg 0 (t :: ts) with
        | error e => simp [hd] at h
        | ok mag =>
            have hbound := parseIntI32DecDigits_bound neg 0 (t :: ts) (by
              cases neg <;> decide)
            simp only [hd] at hbound
            simp only [hd] at h
            by_cases hneg : neg = true
            · simp [hneg] at h
              by_cases hzero : mag = 0
              · simp [hzero] at h
                omega
              · simp [hzero] at h
                have hle : mag ≤ 2 ^ 31 := by
                  simpa [hneg] using hbound
                omega
            · simp [hneg] at h
              have hle : mag ≤ 2 ^ 31 - 1 := by
                simpa [hneg] using hbound
              omega

theorem parseIntI32DecBody_error_cases {neg : Bool} {tail : List UInt8}
    {code : Nat} (h : parseIntI32DecBody neg tail = .error code) :
    code = parseIntInvalidCharacterCode ∨ code = parseIntOverflowCode := by
  cases tail with
  | nil => simp [parseIntI32DecBody] at h; exact Or.inl h.symm
  | cons t ts =>
      simp only [parseIntI32DecBody] at h
      by_cases hbad : t = 95 ∨ ts.getLast?.getD t = 95
      · simp [hbad] at h
        exact Or.inl h.symm
      · simp [hbad] at h
        cases hd : parseIntI32DecDigits neg 0 (t :: ts) with
        | error e =>
            simp [hd] at h
            subst h
            exact parseIntI32DecDigits_error_cases hd
        | ok mag =>
            simp only [hd] at h
            cases neg <;> by_cases hm : mag = 0 <;>
              simp [hm] at h

theorem parseIntI32Dec_bits_lt {bs : List UInt8} {n : Nat}
    (h : parseIntI32Dec bs = .ok n) : n < 2 ^ 32 := by
  unfold parseIntI32Dec at h
  cases bs with
  | nil => simp at h
  | cons b0 rest =>
      let neg := b0.toNat = 0x2D
      let tail := if b0.toNat = 0x2B || neg then rest else b0 :: rest
      apply parseIntI32DecBody_bits_lt neg tail
      simpa [neg, tail] using h

theorem parseIntI32Dec_error_cases {bs : List UInt8} {code : Nat}
    (h : parseIntI32Dec bs = .error code) :
    code = parseIntInvalidCharacterCode ∨ code = parseIntOverflowCode := by
  unfold parseIntI32Dec at h
  cases bs with
  | nil => simp at h; exact Or.inl h.symm
  | cons b0 rest =>
      let neg := b0.toNat = 0x2D
      let tail := if b0.toNat = 0x2B || neg then rest else b0 :: rest
      apply parseIntI32DecBody_error_cases (neg := neg) (tail := tail)
      simpa [neg, tail] using h

private def parseIntSubSlice (d : SliceDesc) (epos : Nat) : SliceDesc :=
  ⟨d.alloc, d.offset + (epos + 1), d.length - (epos + 1), d.mode⟩

private def parseIntEntryState (h : Heap) (d : SliceDesc) (epos : Nat) : State :=
  { env := [⟨0, .slice d Ty.u8, .const⟩,
            ⟨1, .scalar (.int false 64 epos), .const⟩],
    heap := h, defers := [], nextAlloc := 0 }

private def parseIntCallState (h : Heap) : State :=
  { initialState with heap := h }

private theorem parseIntEntryState_lookup0 (h : Heap) (d : SliceDesc) (epos : Nat) :
    Env.lookup (parseIntEntryState h d epos).env 0 =
      some ⟨0, .slice d Ty.u8, .const⟩ := by
  simp [parseIntEntryState, Env.lookup]

private theorem parseIntEntryState_lookup1 (h : Heap) (d : SliceDesc) (epos : Nat) :
    Env.lookup (parseIntEntryState h d epos).env 1 =
      some ⟨1, .scalar (.int false 64 epos), .const⟩ := by
  simp [parseIntEntryState, Env.lookup]

private theorem env_lookup_cons_ne (id : LocalId) (b : Binding) (env : Env)
    (h : b.id ≠ id) : Env.lookup (b :: env) id = Env.lookup env id := by
  by_cases hb : b.id = id
  · contradiction
  · simp [Env.lookup, hb]

private theorem parseIntSubslice_to_end (d : SliceDesc) (epos : Nat)
    (hle : epos + 1 ≤ d.length) :
    Slice.subslice? d (epos + 1) d.length =
      .ok (parseIntSubSlice d epos) := by
  have hb : Slice.subBounds d (epos + 1) d.length = true := by
    have h : epos + 1 ≤ d.length ∧ d.length ≤ d.length := by omega
    simp [Slice.subBounds, h]
  unfold Slice.subslice?
  simp [hb, parseIntSubSlice]

private theorem parseInt_expr_errLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (code : Nat) :
    runTask p o (fuel + 1) (.expr st (.errLit s ty code)) =
      .ev (.ok (.err ty code) st) := by
  rw [runTask.eq_def]

private theorem parseInt_expr_sliceToEnd
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (base lo : Expr)
    (va vl : Val) (st1 st2 : State)
    (hbase : runTask p o fuel (.expr st base) = .ev (.ok va st1))
    (hlo : runTask p o fuel (.expr st1 lo) = .ev (.ok vl st2))
    (d : SliceDesc) (l : Nat) (hva : va = .slice d Ty.u8)
    (hvl : vl.asNat? = some l)
    (d' : SliceDesc)
    (hsub : Slice.subslice? d l d.length = .ok d') :
    runTask p o (fuel + 1)
        (.expr st (.builtin s ty .sliceToEnd [base, lo])) =
      .ev (.ok (.slice d' Ty.u8) st2) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hlo, hva, hvl, hsub,
    Ty.byteSize?, Ty.u8, Nat.mul_one]

private theorem parseInt_expr_parseIntI32_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a : Expr) (va : Val) (st1 : State)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok va st1))
    (d : SliceDesc) (bytes : List UInt8) (hva : va = .slice d Ty.u8)
    (hbytes : sliceBytes? d st1.heap = .ok bytes)
    (n : Nat) (hdec : parseIntI32Dec bytes = .ok n)
    (hbound : n < 2 ^ 32) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s parseIntErrorTy .parseIntI32 [a])) =
      .ev (.ok (.ok parseIntErrorTy (.scalar (.int true 32 n))) st1) := by
  have hof : Val.ofIntAt? Ty.i32 n = some (.scalar (.int true 32 n)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hbound]
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hva, hbytes, hdec, hof, ty_beq_self]

private theorem parseInt_expr_sliceToEnd_sub_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (base lo : Expr)
    (va vl : Val) (st1 st2 : State)
    (hbase : runTask p o fuel (.expr st base) = .ev (.ok va st1))
    (hlo : runTask p o fuel (.expr st1 lo) = .ev (.ok vl st2))
    (d : SliceDesc) (l : Nat) (hva : va = .slice d Ty.u8)
    (hvl : vl.asNat? = some l)
    (f : MemFault)
    (hsub : Slice.subslice? d l d.length = .error f) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s ty .sliceToEnd [base, lo])) =
      .ev (.fault (.mem f)) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hlo, hva, hvl, hsub,
    Ty.byteSize?, Ty.u8, Nat.mul_one]

private theorem parseInt_expr_parseIntI32_arg_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a : Expr) (f : SemFault)
    (ha : runTask p o fuel (.expr st a) = .ev (.fault f)) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s parseIntErrorTy .parseIntI32 [a])) =
      .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

private theorem parseInt_expr_parseIntI32_read_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a : Expr) (va : Val) (st1 : State)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok va st1))
    (d : SliceDesc) (hva : va = .slice d Ty.u8)
    (f : AccessFault)
    (hbytes : sliceBytes? d st1.heap = .error f) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s parseIntErrorTy .parseIntI32 [a])) =
      .ev (.fault (liftAccess f)) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hva, hbytes, ty_beq_self]

private theorem parseInt_stmt_decl_fault (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt) (f : SemFault)
    (hinit : runTask p o fuel (.expr st init) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit]

private theorem parseInt_stmt_block_faulted (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (f : SemFault)
    (hbody : runTask p o (F + 1)
      (.stmt { st with defers := [] } body) = .ex (.faulted f)) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbody]

private theorem parseInt_call_faulted (p : Program) (o : ExternOracle)
    (fuel : Nat) (fid : Nat) (args : List Val) (st : State) (f : Func)
    (fault : SemFault) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.faulted fault)) :
    runTask p o (fuel + 1) (.call fid args st) = .run (.fault fault) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody]

private theorem parseInt_expr_parseIntI32_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a : Expr) (va : Val) (st1 : State)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok va st1))
    (d : SliceDesc) (bytes : List UInt8) (hva : va = .slice d Ty.u8)
    (hbytes : sliceBytes? d st1.heap = .ok bytes)
    (code : Nat) (hdec : parseIntI32Dec bytes = .error code) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s parseIntErrorTy .parseIntI32 [a])) =
      .ev (.ok (.err parseIntErrorTy code) st1) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hva, hbytes, hdec, ty_beq_self]

private theorem parseInt_stmt_decl (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    (v : Val) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem parseInt_stmt_switch_default (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (scrut : Expr)
    (arms : List (Pat × Stmt)) (dflt : Stmt) (v : Val) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) = .ev (.ok v st'))
    (hnone : firstArm arms v = none)
    (hdflt : runTask p o fuel (.stmt st' dflt) = r) :
    runTask p o (fuel + 1)
        (.stmt st (.switchStmt s scrut arms (some dflt))) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hnone, hdflt]

private theorem parseInt_stmt_switch_hit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (scrut : Expr)
    (arms : List (Pat × Stmt)) (dflt : Stmt) (v : Val) (body : Stmt)
    (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) = .ev (.ok v st'))
    (hhit : firstArm arms v = some body)
    (hbody : runTask p o fuel (.stmt st' body) = r) :
    runTask p o (fuel + 1)
        (.stmt st (.switchStmt s scrut arms (some dflt))) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hhit, hbody]

private theorem parseInt_stmt_tryStmt_ok (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (e : Expr) (x : LocalId)
    (body : Stmt) (errTy : Ty) (payload : Val) (r : TaskRes)
    (he : runTask p o fuel (.expr st e) =
      .ev (.ok (.ok errTy payload) st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, payload, .const⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.tryStmt s e x body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, he, hbody]

private theorem parseInt_call_returned_errorUnion_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (ok : Ty) (v : Val) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs ok)
    (hvok : v.hasTy ok = true)
    (hnotret : v.hasTy (.errorUnion errs ok) = false)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.returned v st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.ok f.ret v)
        { st' with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, hnotret, hvok, TaskRes.asExit]

private theorem parseInt_firstArm_err (code : Nat)
    (hcode : code = 0 ∨ code = 1) :
    firstArm (parseIntErrorCodes.map parseIntErrArm)
        (.err parseIntErrorTy code) =
      some (parseIntErrArm code).2 := by
  rcases hcode with rfl | rfl <;>
    simp [parseIntErrorCodes, parseIntOverflowCode,
      parseIntInvalidCharacterCode, parseIntErrArm, firstArm, Pat.matches,
      Val.asErr?]

private theorem parseInt_firstArm_ok (v : Val) :
    firstArm (parseIntErrorCodes.map parseIntErrArm)
        (.ok parseIntErrorTy v) = none := by
  simp [parseIntErrorCodes, parseIntOverflowCode,
    parseIntInvalidCharacterCode, parseIntErrArm, firstArm, Pat.matches,
    Val.asErr?]

private theorem parseInt_body_ok
    (h : Heap) (d : SliceDesc) (epos : Nat) (bytes : List UInt8) (n : Nat)
    (hepos : epos + 1 ≤ d.length)
    (hepos_lt : epos + 1 < 2 ^ 64)
    (hbytes : sliceBytes? (parseIntSubSlice d epos) h = .ok bytes)
    (hdec : parseIntI32Dec bytes = .ok n)
    (hbound : n < 2 ^ 32) :
    ∃ stBody : State,
      runTask parseIntProgram ExternOracle.never 15
          (.stmt (parseIntEntryState h d epos) parseIntBody) =
        .ex (.returned (.scalar (.int true 32 n)) stBody) ∧
      stBody.heap = h ∧ stBody.defers = [] ∧ stBody.nextAlloc = 0 := by
  let p : Program := parseIntProgram
  let o : ExternOracle := ExternOracle.never
  let stEntry : State := parseIntEntryState h d epos
  let payload : Val := .scalar (.int true 32 n)
  let innerVal : Val := .ok parseIntErrorTy payload
  have hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, .slice d Ty.u8, .const⟩ :=
    parseIntEntryState_lookup0 h d epos
  have hlook1 : Env.lookup stEntry.env 1 =
      some ⟨1, .scalar (.int false 64 epos), .const⟩ :=
    parseIntEntryState_lookup1 h d epos
  have hLoc0 : runTask p o 12
      (.expr stEntry (.local s100 0 parseIntSliceTy)) =
      .ev (.ok (.slice d Ty.u8) stEntry) :=
    runTask_expr_local p o 11 stEntry s100 0 parseIntSliceTy
      ⟨0, .slice d Ty.u8, .const⟩ hlook0
  have hLoc1 : runTask p o 11
      (.expr stEntry (.local s100 1 Ty.usize)) =
      .ev (.ok (.scalar (.int false 64 epos)) stEntry) :=
    runTask_expr_local p o 10 stEntry s100 1 Ty.usize
      ⟨1, .scalar (.int false 64 epos), .const⟩ hlook1
  have h1lt : (1 : Nat) < 2 ^ 64 := by decide
  have hof1 : Val.ofIntAt? Ty.usize 1 =
      some (.scalar (.int false 64 1)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, h1lt]
  have hLit1 : runTask p o 11
      (.expr stEntry (.intLit s100 Ty.usize 1)) =
      .ev (.ok (.scalar (.int false 64 1)) stEntry) :=
    runTask_expr_intLit p o 10 stEntry s100 Ty.usize 1 _ hof1
  have haddVal : evalBin .add
      (.scalar (.int false 64 epos)) (.scalar (.int false 64 1)) =
      .ok (.scalar (.int false 64 (epos + 1))) := by
    have hof : Val.ofIntAt? Ty.usize (epos + 1) =
        some (.scalar (.int false 64 (epos + 1))) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, hepos_lt]
    simp [evalBin, Val.ty?, Val.asNat?, hepos_lt, hof]
  have hAdd : runTask p o 12
      (.expr stEntry
        (.binop s100 Ty.usize .add
          (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1))) =
      .ev (.ok (.scalar (.int false 64 (epos + 1))) stEntry) :=
    runTask_expr_binop p o 11 stEntry s100 Ty.usize .add
      (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1)
      (.scalar (.int false 64 epos)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (epos + 1))) hLoc1 hLit1 haddVal
  have hSub := parseIntSubslice_to_end d epos hepos
  have hSlice : runTask p o 13 (.expr stEntry parseIntSliceExpr) =
      .ev (.ok (.slice (parseIntSubSlice d epos) Ty.u8) stEntry) := by
    simpa [parseIntSliceExpr] using
      parseInt_expr_sliceToEnd p o 12 stEntry s100 parseIntSliceTy
        (.local s100 0 parseIntSliceTy)
        (.binop s100 Ty.usize .add
          (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1))
        (.slice d Ty.u8) (.scalar (.int false 64 (epos + 1)))
        stEntry stEntry hLoc0 hAdd d (epos + 1) rfl rfl
        (parseIntSubSlice d epos) hSub
  have hInner : runTask p o 14 (.expr stEntry parseIntInnerExpr) =
      .ev (.ok innerVal stEntry) := by
    simpa [parseIntInnerExpr, innerVal, payload] using
      parseInt_expr_parseIntI32_ok p o 13 stEntry s100 parseIntSliceExpr
        (.slice (parseIntSubSlice d epos) Ty.u8) stEntry hSlice
        (parseIntSubSlice d epos) bytes rfl hbytes n hdec hbound
  let stTmp : State :=
    { stEntry with env := ⟨2, innerVal, .const⟩ :: stEntry.env }
  have hlook2 : Env.lookup stTmp.env 2 = some ⟨2, innerVal, .const⟩ := by
    simp [stTmp, Env.lookup]
  have hScrut13 : runTask p o 13
      (.expr stTmp (.local s100 2 parseIntErrorTy)) =
      .ev (.ok innerVal stTmp) :=
    runTask_expr_local p o 12 stTmp s100 2 parseIntErrorTy
      ⟨2, innerVal, .const⟩ hlook2
  have hScrut12 : runTask p o 12
      (.expr stTmp (.local s100 2 parseIntErrorTy)) =
      .ev (.ok innerVal stTmp) :=
    runTask_expr_local p o 11 stTmp s100 2 parseIntErrorTy
      ⟨2, innerVal, .const⟩ hlook2
  let stPayload : State :=
    { stTmp with env := ⟨4, payload, .const⟩ :: stTmp.env }
  have hlook4 : Env.lookup stPayload.env 4 = some ⟨4, payload, .const⟩ := by
    simp [stPayload, Env.lookup]
  have hLoc4 : runTask p o 11
      (.expr stPayload (.local s100 4 Ty.i32)) =
      .ev (.ok payload stPayload) :=
    runTask_expr_local p o 10 stPayload s100 4 Ty.i32
      ⟨4, payload, .const⟩ hlook4
  have hRet12 : runTask p o 12
      (.stmt stPayload (.ret s100 (.local s100 4 Ty.i32))) =
      .ex (.returned payload stPayload) :=
    runTask_stmt_ret p o 11 stPayload s100 (.local s100 4 Ty.i32)
      payload stPayload hLoc4
  have hTry13 : runTask p o 13 (.stmt stTmp parseIntSuccessBody) =
      .ex (.returned payload stPayload) := by
    simpa [parseIntSuccessBody, payload, stPayload] using
      parseInt_stmt_tryStmt_ok p o 12 stTmp stTmp s100
        (.local s100 2 parseIntErrorTy) 4
        (.ret s100 (.local s100 4 Ty.i32)) parseIntErrorTy payload
        (.ex (.returned payload stPayload)) hScrut12 hRet12
  have hnone : firstArm (parseIntErrorCodes.map parseIntErrArm) innerVal =
      none := by
    simpa [innerVal, payload] using parseInt_firstArm_ok payload
  have hSwitch14 : runTask p o 14
      (.stmt stTmp
        (.switchStmt s100 (.local s100 2 parseIntErrorTy)
          (parseIntErrorCodes.map parseIntErrArm)
          (some parseIntSuccessBody))) =
      .ex (.returned payload stPayload) :=
    parseInt_stmt_switch_default p o 13 stTmp stTmp s100
      (.local s100 2 parseIntErrorTy)
      (parseIntErrorCodes.map parseIntErrArm) parseIntSuccessBody
      innerVal (.ex (.returned payload stPayload))
      hScrut13 hnone hTry13
  have hBody15 : runTask p o 15 (.stmt stEntry parseIntBody) =
      .ex (.returned payload stPayload) := by
    simpa [parseIntBody, stTmp] using
      parseInt_stmt_decl p o 14 stEntry stEntry s100 .const 2
        parseIntErrorTy parseIntInnerExpr
        (.switchStmt s100 (.local s100 2 parseIntErrorTy)
          (parseIntErrorCodes.map parseIntErrArm)
          (some parseIntSuccessBody))
        innerVal (.ex (.returned payload stPayload)) hInner hSwitch14
  refine ⟨stPayload, ?_, ?_, ?_, ?_⟩
  · simpa [p, o, stEntry, parseIntProgram] using hBody15
  · simp [stPayload, stTmp, stEntry, parseIntEntryState]
  · simp [stPayload, stTmp, stEntry, parseIntEntryState]
  · simp [stPayload, stTmp, stEntry, parseIntEntryState]

private theorem parseInt_body_err
    (h : Heap) (d : SliceDesc) (epos : Nat) (bytes : List UInt8) (code : Nat)
    (hepos : epos + 1 ≤ d.length)
    (hepos_lt : epos + 1 < 2 ^ 64)
    (hbytes : sliceBytes? (parseIntSubSlice d epos) h = .ok bytes)
    (hdec : parseIntI32Dec bytes = .error code)
    (hcode : code = 0 ∨ code = 1) :
    ∃ stBody : State,
      runTask parseIntProgram ExternOracle.never 15
          (.stmt (parseIntEntryState h d epos) parseIntBody) =
        .ex (.returned (.err parseIntRetTy 0) stBody) ∧
      stBody.heap = h ∧ stBody.defers = [] ∧ stBody.nextAlloc = 0 := by
  let p : Program := parseIntProgram
  let o : ExternOracle := ExternOracle.never
  let stEntry : State := parseIntEntryState h d epos
  let innerVal : Val := .err parseIntErrorTy code
  have hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, .slice d Ty.u8, .const⟩ :=
    parseIntEntryState_lookup0 h d epos
  have hlook1 : Env.lookup stEntry.env 1 =
      some ⟨1, .scalar (.int false 64 epos), .const⟩ :=
    parseIntEntryState_lookup1 h d epos
  have hLoc0 : runTask p o 12
      (.expr stEntry (.local s100 0 parseIntSliceTy)) =
      .ev (.ok (.slice d Ty.u8) stEntry) :=
    runTask_expr_local p o 11 stEntry s100 0 parseIntSliceTy
      ⟨0, .slice d Ty.u8, .const⟩ hlook0
  have hLoc1 : runTask p o 11
      (.expr stEntry (.local s100 1 Ty.usize)) =
      .ev (.ok (.scalar (.int false 64 epos)) stEntry) :=
    runTask_expr_local p o 10 stEntry s100 1 Ty.usize
      ⟨1, .scalar (.int false 64 epos), .const⟩ hlook1
  have h1lt : (1 : Nat) < 2 ^ 64 := by decide
  have hof1 : Val.ofIntAt? Ty.usize 1 =
      some (.scalar (.int false 64 1)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, h1lt]
  have hLit1 : runTask p o 11
      (.expr stEntry (.intLit s100 Ty.usize 1)) =
      .ev (.ok (.scalar (.int false 64 1)) stEntry) :=
    runTask_expr_intLit p o 10 stEntry s100 Ty.usize 1 _ hof1
  have haddVal : evalBin .add
      (.scalar (.int false 64 epos)) (.scalar (.int false 64 1)) =
      .ok (.scalar (.int false 64 (epos + 1))) := by
    have hof : Val.ofIntAt? Ty.usize (epos + 1) =
        some (.scalar (.int false 64 (epos + 1))) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, hepos_lt]
    simp [evalBin, Val.ty?, Val.asNat?, hepos_lt, hof]
  have hAdd : runTask p o 12
      (.expr stEntry
        (.binop s100 Ty.usize .add
          (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1))) =
      .ev (.ok (.scalar (.int false 64 (epos + 1))) stEntry) :=
    runTask_expr_binop p o 11 stEntry s100 Ty.usize .add
      (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1)
      (.scalar (.int false 64 epos)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (epos + 1))) hLoc1 hLit1 haddVal
  have hSub := parseIntSubslice_to_end d epos hepos
  have hSlice : runTask p o 13 (.expr stEntry parseIntSliceExpr) =
      .ev (.ok (.slice (parseIntSubSlice d epos) Ty.u8) stEntry) := by
    simpa [parseIntSliceExpr] using
      parseInt_expr_sliceToEnd p o 12 stEntry s100 parseIntSliceTy
        (.local s100 0 parseIntSliceTy)
        (.binop s100 Ty.usize .add
          (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1))
        (.slice d Ty.u8) (.scalar (.int false 64 (epos + 1)))
        stEntry stEntry hLoc0 hAdd d (epos + 1) rfl rfl
        (parseIntSubSlice d epos) hSub
  have hInner : runTask p o 14 (.expr stEntry parseIntInnerExpr) =
      .ev (.ok innerVal stEntry) := by
    simpa [parseIntInnerExpr, innerVal] using
      parseInt_expr_parseIntI32_err p o 13 stEntry s100 parseIntSliceExpr
        (.slice (parseIntSubSlice d epos) Ty.u8) stEntry hSlice
        (parseIntSubSlice d epos) bytes rfl hbytes code hdec
  let stTmp : State :=
    { stEntry with env := ⟨2, innerVal, .const⟩ :: stEntry.env }
  have hlook2 : Env.lookup stTmp.env 2 = some ⟨2, innerVal, .const⟩ := by
    simp [stTmp, Env.lookup]
  have hScrut13 : runTask p o 13
      (.expr stTmp (.local s100 2 parseIntErrorTy)) =
      .ev (.ok innerVal stTmp) :=
    runTask_expr_local p o 12 stTmp s100 2 parseIntErrorTy
      ⟨2, innerVal, .const⟩ hlook2
  have hhit : firstArm (parseIntErrorCodes.map parseIntErrArm) innerVal =
      some (parseIntErrArm code).2 := by
    simpa [innerVal] using parseInt_firstArm_err code hcode
  let stArm : State :=
    { stTmp with env := ⟨3, innerVal, .const⟩ :: stTmp.env }
  have hExprErr12 : runTask p o 12
      (.expr stTmp (.errLit s100 parseIntErrorTy code)) =
      .ev (.ok innerVal stTmp) :=
    parseInt_expr_errLit p o 11 stTmp s100 parseIntErrorTy code
  have hExprRet11 : runTask p o 11
      (.expr stArm (.errLit s100 parseIntRetTy 0)) =
      .ev (.ok (.err parseIntRetTy 0) stArm) :=
    parseInt_expr_errLit p o 10 stArm s100 parseIntRetTy 0
  have hRet12 : runTask p o 12
      (.stmt stArm (.ret s100 (.errLit s100 parseIntRetTy 0))) =
      .ex (.returned (.err parseIntRetTy 0) stArm) :=
    runTask_stmt_ret p o 11 stArm s100 (.errLit s100 parseIntRetTy 0)
      (.err parseIntRetTy 0) stArm hExprRet11
  have hArm13 : runTask p o 13
      (.stmt stTmp
        (.decl s100 .const 3 parseIntErrorTy
          (.errLit s100 parseIntErrorTy code)
          (.ret s100 (.errLit s100 parseIntRetTy 0)))) =
      .ex (.returned (.err parseIntRetTy 0) stArm) := by
    simpa [stArm, innerVal] using
      parseInt_stmt_decl p o 12 stTmp stTmp s100 .const 3
        parseIntErrorTy (.errLit s100 parseIntErrorTy code)
        (.ret s100 (.errLit s100 parseIntRetTy 0))
        innerVal (.ex (.returned (.err parseIntRetTy 0) stArm))
        hExprErr12 hRet12
  have hSwitch14 : runTask p o 14
      (.stmt stTmp
        (.switchStmt s100 (.local s100 2 parseIntErrorTy)
          (parseIntErrorCodes.map parseIntErrArm)
          (some parseIntSuccessBody))) =
      .ex (.returned (.err parseIntRetTy 0) stArm) :=
    parseInt_stmt_switch_hit p o 13 stTmp stTmp s100
      (.local s100 2 parseIntErrorTy)
      (parseIntErrorCodes.map parseIntErrArm) parseIntSuccessBody
      innerVal (parseIntErrArm code).2
      (.ex (.returned (.err parseIntRetTy 0) stArm))
      hScrut13 hhit hArm13
  have hBody15 : runTask p o 15 (.stmt stEntry parseIntBody) =
      .ex (.returned (.err parseIntRetTy 0) stArm) := by
    simpa [parseIntBody, stTmp] using
      parseInt_stmt_decl p o 14 stEntry stEntry s100 .const 2
        parseIntErrorTy parseIntInnerExpr
        (.switchStmt s100 (.local s100 2 parseIntErrorTy)
          (parseIntErrorCodes.map parseIntErrArm)
          (some parseIntSuccessBody))
        innerVal (.ex (.returned (.err parseIntRetTy 0) stArm))
        hInner hSwitch14
  refine ⟨stArm, ?_, ?_, ?_, ?_⟩
  · simpa [p, o, stEntry, parseIntProgram] using hBody15
  · simp [stArm, stTmp, stEntry, parseIntEntryState]
  · simp [stArm, stTmp, stEntry, parseIntEntryState]
  · simp [stArm, stTmp, stEntry, parseIntEntryState]

private theorem parseInt_state_defers_nil (st : State) (h : st.defers = []) :
    ({ st with defers := [] } : State) = st := by
  cases st with
  | mk env heap defers nextAlloc => simp_all

private theorem parseInt_call_restore (h : Heap) (stBody : State)
    (hheap : stBody.heap = h) (hdef : stBody.defers = [])
    (hnext : stBody.nextAlloc = 0) :
    State.mk (parseIntCallState h).env stBody.heap
        (parseIntCallState h).defers stBody.nextAlloc =
      parseIntCallState h := by
  cases stBody with
  | mk env heap defers nextAlloc =>
      simp_all [parseIntCallState, initialState]

private theorem parseInt_program_denotation_ok
    (h : Heap) (d : SliceDesc) (epos : Nat) (bytes : List UInt8) (n : Nat)
    (hepos : epos + 1 ≤ d.length)
    (hepos_lt : epos + 1 < 2 ^ 64)
    (hbytes : sliceBytes? (parseIntSubSlice d epos) h = .ok bytes)
    (hdec : parseIntI32Dec bytes = .ok n) :
    call parseIntProgram ExternOracle.never 17 0
        [.slice d Ty.u8, .scalar (.int false 64 epos)]
        (parseIntCallState h) =
      .ok (.ok parseIntRetTy (.scalar (.int true 32 n)))
        (parseIntCallState h) := by
  have hbound := parseIntI32Dec_bits_lt hdec
  obtain ⟨stBody, hbody, hheap, hdef, hnext⟩ :=
    parseInt_body_ok h d epos bytes n hepos hepos_lt hbytes hdec hbound
  let st0 : State := parseIntCallState h
  let args : List Val := [.slice d Ty.u8, .scalar (.int false 64 epos)]
  let v : Val := .scalar (.int true 32 n)
  let stEntry : State := parseIntEntryState h d epos
  have hEntry : stEntry =
      { st0 with
        env := Env.ofParams parseIntFunc.params args,
        defers := [] } := by
    simp [stEntry, parseIntEntryState, st0, parseIntCallState, parseIntFunc,
      args, Env.ofParams, initialState]
  have hbody' : runTask parseIntProgram ExternOracle.never 15
      (.stmt { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
        parseIntBody) =
      .ex (.returned v stBody) := by
    rw [← hEntry]
    simpa [v] using hbody
  have hBlock16 : runTask parseIntProgram ExternOracle.never 16
      (.stmt { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
        (Stmt.block parseIntFunc.span parseIntBody)) =
      .ex (.returned v stBody) := by
    have hb := runTask_stmt_block_returned parseIntProgram
      ExternOracle.never 14
      { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
      parseIntFunc.span parseIntBody v stBody hbody' hdef
    rw [parseInt_state_defers_nil stBody hdef] at hb
    simpa [parseIntFunc] using hb
  have hfunc : parseIntProgram.func? 0 = some parseIntFunc := by
    simp [parseIntProgram, parseIntFunc, Program.func?]
  have hlen : args.length = parseIntFunc.params.length := by
    simp [args, parseIntFunc]
  have hret : parseIntFunc.ret = parseIntRetTy := rfl
  have hvok : v.hasTy Ty.i32 = true := by
    simp [v, Val.hasTy, Val.ty?]
    exact ty_beq_self Ty.i32
  have hnotret : v.hasTy parseIntRetTy = false := by
    simp [v, parseIntRetTy, Val.hasTy, Val.ty?]
    change Ty.eq Ty.i32 parseIntRetTy = false
    rfl
  have hcall := parseInt_call_returned_errorUnion_ok
    parseIntProgram ExternOracle.never 16 0 args st0 parseIntFunc
    (List.range 12) Ty.i32 v stBody hfunc hlen hret hvok hnotret hBlock16
  have hstate : ({ stBody with env := st0.env, defers := st0.defers } : State) =
      st0 := by
    have h := parseInt_call_restore h stBody hheap hdef hnext
    simpa [st0, parseIntCallState, initialState] using h
  have hrun : runTask parseIntProgram ExternOracle.never 17
      (.call 0 args st0) =
      .run (.ok (.ok parseIntRetTy v) st0) := by
    simpa [hstate, hret] using hcall
  have hcallRes : call parseIntProgram ExternOracle.never 17 0 args st0 =
      .ok (.ok parseIntRetTy v) st0 := by
    rw [call, hrun]
    rfl
  simpa [v, args] using hcallRes

private theorem parseInt_program_denotation_err
    (h : Heap) (d : SliceDesc) (epos : Nat) (bytes : List UInt8) (code : Nat)
    (hepos : epos + 1 ≤ d.length)
    (hepos_lt : epos + 1 < 2 ^ 64)
    (hbytes : sliceBytes? (parseIntSubSlice d epos) h = .ok bytes)
    (hdec : parseIntI32Dec bytes = .error code) :
    call parseIntProgram ExternOracle.never 17 0
        [.slice d Ty.u8, .scalar (.int false 64 epos)]
        (parseIntCallState h) =
      .ok (.err parseIntRetTy 0) (parseIntCallState h) := by
  have hcode : code = 0 ∨ code = 1 := by
    rcases parseIntI32Dec_error_cases hdec with h | h <;>
      simp [parseIntInvalidCharacterCode, parseIntOverflowCode] at h <;>
      omega
  obtain ⟨stBody, hbody, hheap, hdef, hnext⟩ :=
    parseInt_body_err h d epos bytes code hepos hepos_lt hbytes hdec hcode
  let st0 : State := parseIntCallState h
  let args : List Val := [.slice d Ty.u8, .scalar (.int false 64 epos)]
  let v : Val := .err parseIntRetTy 0
  let stEntry : State := parseIntEntryState h d epos
  have hEntry : stEntry =
      { st0 with
        env := Env.ofParams parseIntFunc.params args,
        defers := [] } := by
    simp [stEntry, parseIntEntryState, st0, parseIntCallState, parseIntFunc,
      args, Env.ofParams, initialState]
  have hbody' : runTask parseIntProgram ExternOracle.never 15
      (.stmt { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
        parseIntBody) =
      .ex (.returned v stBody) := by
    rw [← hEntry]
    simpa [v] using hbody
  have hBlock16 : runTask parseIntProgram ExternOracle.never 16
      (.stmt { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
        (Stmt.block parseIntFunc.span parseIntBody)) =
      .ex (.returned v stBody) := by
    have hb := runTask_stmt_block_returned parseIntProgram
      ExternOracle.never 14
      { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
      parseIntFunc.span parseIntBody v stBody hbody' hdef
    rw [parseInt_state_defers_nil stBody hdef] at hb
    simpa [parseIntFunc] using hb
  have hfunc : parseIntProgram.func? 0 = some parseIntFunc := by
    simp [parseIntProgram, parseIntFunc, Program.func?]
  have hlen : args.length = parseIntFunc.params.length := by
    simp [args, parseIntFunc]
  have hty : v.hasTy parseIntRetTy = true := by
    simp [v, parseIntRetTy, Val.hasTy, Val.ty?]
    exact ty_beq_self parseIntRetTy
  have hcall := runTask_call_returned parseIntProgram ExternOracle.never 16
    0 args st0 parseIntFunc v stBody hfunc hlen hBlock16 hty
  have hstate : ({ stBody with env := st0.env, defers := st0.defers } : State) =
      st0 := by
    have h := parseInt_call_restore h stBody hheap hdef hnext
    simpa [st0, parseIntCallState, initialState] using h
  have hrun : runTask parseIntProgram ExternOracle.never 17
      (.call 0 args st0) =
      .run (.ok v st0) := by
    simpa [hstate] using hcall
  have hcallRes : call parseIntProgram ExternOracle.never 17 0 args st0 =
      .ok v st0 := by
    rw [call, hrun]
    rfl
  simpa [v, args] using hcallRes

theorem parseInt_program_denotation
    (h : Heap) (d : SliceDesc) (epos : Nat) (bytes : List UInt8)
    (hepos : epos + 1 ≤ d.length)
    (hepos_lt : epos + 1 < 2 ^ 64)
    (hbytes : sliceBytes? (parseIntSubSlice d epos) h = .ok bytes) :
    match parseIntI32Dec bytes with
    | .ok n =>
        call parseIntProgram ExternOracle.never 17 0
            [.slice d Ty.u8, .scalar (.int false 64 epos)]
            (parseIntCallState h) =
          .ok (.ok parseIntRetTy (.scalar (.int true 32 n)))
            (parseIntCallState h)
    | .error _ =>
        call parseIntProgram ExternOracle.never 17 0
            [.slice d Ty.u8, .scalar (.int false 64 epos)]
            (parseIntCallState h) =
          .ok (.err parseIntRetTy 0) (parseIntCallState h) := by
  cases hd : parseIntI32Dec bytes with
  | ok n =>
      exact parseInt_program_denotation_ok h d epos bytes n hepos hepos_lt
        hbytes hd
  | error code =>
      exact parseInt_program_denotation_err h d epos bytes code hepos
        hepos_lt hbytes hd

private theorem parseIntSubslice_to_end_oob (d : SliceDesc) (epos : Nat)
    (hgt : d.length < epos + 1) :
    Slice.subslice? d (epos + 1) d.length = .error .outOfBounds := by
  have hb : Slice.subBounds d (epos + 1) d.length = false := by
    have h : ¬ epos + 1 ≤ d.length := by omega
    simp [Slice.subBounds, h]
  unfold Slice.subslice?
  simp [hb]

private theorem parseInt_program_denotation_oob
    (h : Heap) (d : SliceDesc) (epos : Nat)
    (hepos_lt : epos + 1 < 2 ^ 64)
    (hgt : d.length < epos + 1) :
    call parseIntProgram ExternOracle.never 17 0
        [.slice d Ty.u8, .scalar (.int false 64 epos)]
        (parseIntCallState h) = .fault (.mem .outOfBounds) := by
  let p : Program := parseIntProgram
  let o : ExternOracle := ExternOracle.never
  let st0 : State := parseIntCallState h
  let args : List Val := [.slice d Ty.u8, .scalar (.int false 64 epos)]
  let stEntry : State := parseIntEntryState h d epos
  have hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, .slice d Ty.u8, .const⟩ :=
    parseIntEntryState_lookup0 h d epos
  have hlook1 : Env.lookup stEntry.env 1 =
      some ⟨1, .scalar (.int false 64 epos), .const⟩ :=
    parseIntEntryState_lookup1 h d epos
  have hLoc0 : runTask p o 12
      (.expr stEntry (.local s100 0 parseIntSliceTy)) =
      .ev (.ok (.slice d Ty.u8) stEntry) :=
    runTask_expr_local p o 11 stEntry s100 0 parseIntSliceTy
      ⟨0, .slice d Ty.u8, .const⟩ hlook0
  have hLoc1 : runTask p o 11
      (.expr stEntry (.local s100 1 Ty.usize)) =
      .ev (.ok (.scalar (.int false 64 epos)) stEntry) :=
    runTask_expr_local p o 10 stEntry s100 1 Ty.usize
      ⟨1, .scalar (.int false 64 epos), .const⟩ hlook1
  have h1lt : (1 : Nat) < 2 ^ 64 := by decide
  have hof1 : Val.ofIntAt? Ty.usize 1 =
      some (.scalar (.int false 64 1)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, h1lt]
  have hLit1 : runTask p o 11
      (.expr stEntry (.intLit s100 Ty.usize 1)) =
      .ev (.ok (.scalar (.int false 64 1)) stEntry) :=
    runTask_expr_intLit p o 10 stEntry s100 Ty.usize 1 _ hof1
  have haddVal : evalBin .add
      (.scalar (.int false 64 epos)) (.scalar (.int false 64 1)) =
      .ok (.scalar (.int false 64 (epos + 1))) := by
    have hof : Val.ofIntAt? Ty.usize (epos + 1) =
        some (.scalar (.int false 64 (epos + 1))) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, hepos_lt]
    simp [evalBin, Val.ty?, Val.asNat?, hepos_lt, hof]
  have hAdd : runTask p o 12
      (.expr stEntry
        (.binop s100 Ty.usize .add
          (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1))) =
      .ev (.ok (.scalar (.int false 64 (epos + 1))) stEntry) :=
    runTask_expr_binop p o 11 stEntry s100 Ty.usize .add
      (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1)
      (.scalar (.int false 64 epos)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (epos + 1))) hLoc1 hLit1 haddVal
  have hSubOob := parseIntSubslice_to_end_oob d epos hgt
  have hSliceFault : runTask p o 13 (.expr stEntry parseIntSliceExpr) =
      .ev (.fault (.mem .outOfBounds)) := by
    simpa [parseIntSliceExpr] using
      parseInt_expr_sliceToEnd_sub_fault p o 12 stEntry s100
        parseIntSliceTy
        (.local s100 0 parseIntSliceTy)
        (.binop s100 Ty.usize .add
          (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1))
        (.slice d Ty.u8) (.scalar (.int false 64 (epos + 1)))
        stEntry stEntry hLoc0 hAdd d (epos + 1) rfl rfl .outOfBounds hSubOob
  have hInnerFault : runTask p o 14 (.expr stEntry parseIntInnerExpr) =
      .ev (.fault (.mem .outOfBounds)) := by
    simpa [parseIntInnerExpr] using
      parseInt_expr_parseIntI32_arg_fault p o 13 stEntry s100
        parseIntSliceExpr (.mem .outOfBounds) hSliceFault
  have hBodyFault : runTask p o 15 (.stmt stEntry parseIntBody) =
      .ex (.faulted (.mem .outOfBounds)) := by
    simpa [parseIntBody] using
      parseInt_stmt_decl_fault p o 14 stEntry s100 .const 2
        parseIntErrorTy parseIntInnerExpr
        (.switchStmt s100 (.local s100 2 parseIntErrorTy)
          (parseIntErrorCodes.map parseIntErrArm)
          (some parseIntSuccessBody))
        (.mem .outOfBounds) hInnerFault
  have hEntry : stEntry =
      { st0 with
        env := Env.ofParams parseIntFunc.params args,
        defers := [] } := by
    simp [stEntry, parseIntEntryState, st0, parseIntCallState, parseIntFunc,
      args, Env.ofParams, initialState]
  have hBody' : runTask parseIntProgram ExternOracle.never 15
      (.stmt { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
        parseIntBody) = .ex (.faulted (.mem .outOfBounds)) := by
    rw [← hEntry]
    simpa [p, o] using hBodyFault
  have hBlock16 : runTask parseIntProgram ExternOracle.never 16
      (.stmt { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
        (Stmt.block parseIntFunc.span parseIntBody)) =
      .ex (.faulted (.mem .outOfBounds)) := by
    have hb := parseInt_stmt_block_faulted parseIntProgram
      ExternOracle.never 14
      { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
      parseIntFunc.span parseIntBody (.mem .outOfBounds) hBody'
    simpa [parseIntFunc] using hb
  have hfunc : parseIntProgram.func? 0 = some parseIntFunc := by
    simp [parseIntProgram, parseIntFunc, Program.func?]
  have hlen : args.length = parseIntFunc.params.length := by
    simp [args, parseIntFunc]
  have hcall := parseInt_call_faulted parseIntProgram ExternOracle.never 16
    0 args st0 parseIntFunc (.mem .outOfBounds) st0 hfunc hlen hBlock16
  have hrun : runTask parseIntProgram ExternOracle.never 17
      (.call 0 args st0) = .run (.fault (.mem .outOfBounds)) := by
    simpa using hcall
  have hcallRes : call parseIntProgram ExternOracle.never 17 0 args st0 =
      .fault (.mem .outOfBounds) := by
    rw [call, hrun]
    rfl
  simpa [args] using hcallRes

private theorem parseInt_program_denotation_read_fault
    (h : Heap) (d : SliceDesc) (epos : Nat)
    (hepos : epos + 1 ≤ d.length)
    (hepos_lt : epos + 1 < 2 ^ 64)
    (f : AccessFault)
    (hbytes : sliceBytes? (parseIntSubSlice d epos) h = .error f) :
    call parseIntProgram ExternOracle.never 17 0
        [.slice d Ty.u8, .scalar (.int false 64 epos)]
        (parseIntCallState h) = .fault (liftAccess f) := by
  let p : Program := parseIntProgram
  let o : ExternOracle := ExternOracle.never
  let st0 : State := parseIntCallState h
  let args : List Val := [.slice d Ty.u8, .scalar (.int false 64 epos)]
  let stEntry : State := parseIntEntryState h d epos
  have hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, .slice d Ty.u8, .const⟩ :=
    parseIntEntryState_lookup0 h d epos
  have hlook1 : Env.lookup stEntry.env 1 =
      some ⟨1, .scalar (.int false 64 epos), .const⟩ :=
    parseIntEntryState_lookup1 h d epos
  have hLoc0 : runTask p o 12
      (.expr stEntry (.local s100 0 parseIntSliceTy)) =
      .ev (.ok (.slice d Ty.u8) stEntry) :=
    runTask_expr_local p o 11 stEntry s100 0 parseIntSliceTy
      ⟨0, .slice d Ty.u8, .const⟩ hlook0
  have hLoc1 : runTask p o 11
      (.expr stEntry (.local s100 1 Ty.usize)) =
      .ev (.ok (.scalar (.int false 64 epos)) stEntry) :=
    runTask_expr_local p o 10 stEntry s100 1 Ty.usize
      ⟨1, .scalar (.int false 64 epos), .const⟩ hlook1
  have h1lt : (1 : Nat) < 2 ^ 64 := by decide
  have hof1 : Val.ofIntAt? Ty.usize 1 =
      some (.scalar (.int false 64 1)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, h1lt]
  have hLit1 : runTask p o 11
      (.expr stEntry (.intLit s100 Ty.usize 1)) =
      .ev (.ok (.scalar (.int false 64 1)) stEntry) :=
    runTask_expr_intLit p o 10 stEntry s100 Ty.usize 1 _ hof1
  have haddVal : evalBin .add
      (.scalar (.int false 64 epos)) (.scalar (.int false 64 1)) =
      .ok (.scalar (.int false 64 (epos + 1))) := by
    have hof : Val.ofIntAt? Ty.usize (epos + 1) =
        some (.scalar (.int false 64 (epos + 1))) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, hepos_lt]
    simp [evalBin, Val.ty?, Val.asNat?, hepos_lt, hof]
  have hAdd : runTask p o 12
      (.expr stEntry
        (.binop s100 Ty.usize .add
          (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1))) =
      .ev (.ok (.scalar (.int false 64 (epos + 1))) stEntry) :=
    runTask_expr_binop p o 11 stEntry s100 Ty.usize .add
      (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1)
      (.scalar (.int false 64 epos)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (epos + 1))) hLoc1 hLit1 haddVal
  have hSub := parseIntSubslice_to_end d epos hepos
  have hSlice : runTask p o 13 (.expr stEntry parseIntSliceExpr) =
      .ev (.ok (.slice (parseIntSubSlice d epos) Ty.u8) stEntry) := by
    simpa [parseIntSliceExpr] using
      parseInt_expr_sliceToEnd p o 12 stEntry s100 parseIntSliceTy
        (.local s100 0 parseIntSliceTy)
        (.binop s100 Ty.usize .add
          (.local s100 1 Ty.usize) (.intLit s100 Ty.usize 1))
        (.slice d Ty.u8) (.scalar (.int false 64 (epos + 1)))
        stEntry stEntry hLoc0 hAdd d (epos + 1) rfl rfl
        (parseIntSubSlice d epos) hSub
  have hInnerFault : runTask p o 14 (.expr stEntry parseIntInnerExpr) =
      .ev (.fault (liftAccess f)) := by
    simpa [parseIntInnerExpr] using
      parseInt_expr_parseIntI32_read_fault p o 13 stEntry s100
        parseIntSliceExpr (.slice (parseIntSubSlice d epos) Ty.u8) stEntry
        hSlice (parseIntSubSlice d epos) rfl f hbytes
  have hBodyFault : runTask p o 15 (.stmt stEntry parseIntBody) =
      .ex (.faulted (liftAccess f)) := by
    simpa [parseIntBody] using
      parseInt_stmt_decl_fault p o 14 stEntry s100 .const 2
        parseIntErrorTy parseIntInnerExpr
        (.switchStmt s100 (.local s100 2 parseIntErrorTy)
          (parseIntErrorCodes.map parseIntErrArm)
          (some parseIntSuccessBody))
        (liftAccess f) hInnerFault
  have hEntry : stEntry =
      { st0 with
        env := Env.ofParams parseIntFunc.params args,
        defers := [] } := by
    simp [stEntry, parseIntEntryState, st0, parseIntCallState, parseIntFunc,
      args, Env.ofParams, initialState]
  have hBody' : runTask parseIntProgram ExternOracle.never 15
      (.stmt { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
        parseIntBody) = .ex (.faulted (liftAccess f)) := by
    rw [← hEntry]
    simpa [p, o] using hBodyFault
  have hBlock16 : runTask parseIntProgram ExternOracle.never 16
      (.stmt { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
        (Stmt.block parseIntFunc.span parseIntBody)) =
      .ex (.faulted (liftAccess f)) := by
    have hb := parseInt_stmt_block_faulted parseIntProgram
      ExternOracle.never 14
      { st0 with
          env := Env.ofParams parseIntFunc.params args, defers := [] }
      parseIntFunc.span parseIntBody (liftAccess f) hBody'
    simpa [parseIntFunc] using hb
  have hfunc : parseIntProgram.func? 0 = some parseIntFunc := by
    simp [parseIntProgram, parseIntFunc, Program.func?]
  have hlen : args.length = parseIntFunc.params.length := by
    simp [args, parseIntFunc]
  have hcall := parseInt_call_faulted parseIntProgram ExternOracle.never 16
    0 args st0 parseIntFunc (liftAccess f) st0 hfunc hlen hBlock16
  have hrun : runTask parseIntProgram ExternOracle.never 17
      (.call 0 args st0) = .run (.fault (liftAccess f)) := by
    simpa using hcall
  have hcallRes : call parseIntProgram ExternOracle.never 17 0 args st0 =
      .fault (liftAccess f) := by
    rw [call, hrun]
    rfl
  simpa [args] using hcallRes

/-! ## Concrete byte-slice witnesses -/

private def asciiBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

theorem witness_parseIntI32Dec_positive :
    parseIntI32Dec (asciiBytes "123") = .ok 123 ∧
      parseIntI32Dec (asciiBytes "+7") = .ok 7 ∧
      parseIntI32Dec (asciiBytes "1_2") = .ok 12 ∧
      parseIntI32Dec (asciiBytes "0012") = .ok 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem witness_parseIntI32Dec_negative :
    parseIntI32Dec (asciiBytes "-0") = .ok 0 ∧
      parseIntI32Dec (asciiBytes "-1") = .ok (2 ^ 32 - 1) ∧
      parseIntI32Dec (asciiBytes "-2147483648") = .ok (2 ^ 31) ∧
      parseIntI32Dec (asciiBytes "2147483647") = .ok 2147483647 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem witness_parseIntI32Dec_bounds :
    parseIntI32Dec (asciiBytes "2147483648") = .error parseIntOverflowCode ∧
      parseIntI32Dec (asciiBytes "-2147483649") = .error parseIntOverflowCode := by
  refine ⟨?_, ?_⟩ <;> rfl

theorem witness_parseIntI32Dec_invalid :
    parseIntI32Dec (asciiBytes "") = .error parseIntInvalidCharacterCode ∧
      parseIntI32Dec (asciiBytes "+") = .error parseIntInvalidCharacterCode ∧
      parseIntI32Dec (asciiBytes "_1") = .error parseIntInvalidCharacterCode ∧
      parseIntI32Dec (asciiBytes "1_") = .error parseIntInvalidCharacterCode ∧
      parseIntI32Dec (asciiBytes "12a") = .error parseIntInvalidCharacterCode ∧
      parseIntI32Dec (asciiBytes " 1") = .error parseIntInvalidCharacterCode := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

private def parseIntWitnessAlloc (bytes : List UInt8) : Alloc :=
  { extent := bytes.length,
    bytes := fun j => bytes.getD j 0,
    init := fun j => decide (j < bytes.length) }

private def parseIntWitnessHeap (bytes : List UInt8) : Heap :=
  Heap.empty.setAlloc 0 (parseIntWitnessAlloc bytes)

private def parseIntWitnessDesc (bytes : List UInt8) : SliceDesc :=
  ⟨0, 0, bytes.length, .readOnly⟩

private def parseIntWitnessUninitHeap (bytes : List UInt8) : Heap :=
  Heap.empty.setAlloc 0
    { extent := bytes.length,
      bytes := fun j => bytes.getD j 0,
      init := fun _ => false }

theorem witness_parseInt_program_positive :
    call parseIntProgram ExternOracle.never 17 0
        [.slice (parseIntWitnessDesc (asciiBytes "e123")) Ty.u8,
         .scalar (.int false 64 0)]
        (parseIntCallState (parseIntWitnessHeap (asciiBytes "e123"))) =
      .ok (.ok parseIntRetTy (.scalar (.int true 32 123)))
        (parseIntCallState (parseIntWitnessHeap (asciiBytes "e123"))) := by
  refine parseInt_program_denotation_ok
    (parseIntWitnessHeap (asciiBytes "e123"))
    (parseIntWitnessDesc (asciiBytes "e123")) 0
    (asciiBytes "123") 123 ?_ ?_ ?_ ?_
  · decide
  · decide
  · rfl
  · rfl

theorem witness_parseInt_program_negative :
    call parseIntProgram ExternOracle.never 17 0
        [.slice (parseIntWitnessDesc (asciiBytes "e-1")) Ty.u8,
         .scalar (.int false 64 0)]
        (parseIntCallState (parseIntWitnessHeap (asciiBytes "e-1"))) =
      .ok (.ok parseIntRetTy (.scalar (.int true 32 (2 ^ 32 - 1))))
        (parseIntCallState (parseIntWitnessHeap (asciiBytes "e-1"))) := by
  refine parseInt_program_denotation_ok
    (parseIntWitnessHeap (asciiBytes "e-1"))
    (parseIntWitnessDesc (asciiBytes "e-1")) 0
    (asciiBytes "-1") (2 ^ 32 - 1) ?_ ?_ ?_ ?_
  · decide
  · decide
  · rfl
  · rfl

theorem witness_parseInt_program_overflow :
    call parseIntProgram ExternOracle.never 17 0
        [.slice (parseIntWitnessDesc (asciiBytes "e2147483648")) Ty.u8,
         .scalar (.int false 64 0)]
        (parseIntCallState
          (parseIntWitnessHeap (asciiBytes "e2147483648"))) =
      .ok (.err parseIntRetTy 0)
        (parseIntCallState
          (parseIntWitnessHeap (asciiBytes "e2147483648"))) := by
  refine parseInt_program_denotation_err
    (parseIntWitnessHeap (asciiBytes "e2147483648"))
    (parseIntWitnessDesc (asciiBytes "e2147483648")) 0
    (asciiBytes "2147483648") parseIntOverflowCode ?_ ?_ ?_ ?_
  · decide
  · decide
  · rfl
  · rfl

theorem witness_parseInt_program_invalid :
    call parseIntProgram ExternOracle.never 17 0
        [.slice (parseIntWitnessDesc (asciiBytes "e1_")) Ty.u8,
         .scalar (.int false 64 0)]
        (parseIntCallState (parseIntWitnessHeap (asciiBytes "e1_"))) =
      .ok (.err parseIntRetTy 0)
        (parseIntCallState (parseIntWitnessHeap (asciiBytes "e1_"))) := by
  refine parseInt_program_denotation_err
    (parseIntWitnessHeap (asciiBytes "e1_"))
    (parseIntWitnessDesc (asciiBytes "e1_")) 0
    (asciiBytes "1_") parseIntInvalidCharacterCode ?_ ?_ ?_ ?_
  · decide
  · decide
  · rfl
  · rfl

theorem witness_parseInt_program_oob :
    call parseIntProgram ExternOracle.never 17 0
        [.slice (parseIntWitnessDesc (asciiBytes "e1")) Ty.u8,
         .scalar (.int false 64 2)]
        (parseIntCallState (parseIntWitnessHeap (asciiBytes "e1"))) =
      .fault (.mem .outOfBounds) := by
  apply parseInt_program_denotation_oob
    (parseIntWitnessHeap (asciiBytes "e1"))
    (parseIntWitnessDesc (asciiBytes "e1")) 2
  · decide
  · decide

theorem witness_parseInt_program_uninitialized :
    call parseIntProgram ExternOracle.never 17 0
        [.slice (parseIntWitnessDesc (asciiBytes "e1")) Ty.u8,
         .scalar (.int false 64 0)]
        (parseIntCallState
          (parseIntWitnessUninitHeap (asciiBytes "e1"))) =
      .fault (.mem .uninitializedRead) := by
  refine parseInt_program_denotation_read_fault
    (parseIntWitnessUninitHeap (asciiBytes "e1"))
    (parseIntWitnessDesc (asciiBytes "e1")) 0 ?_ ?_
    (.mem .uninitializedRead) ?_
  · decide
  · decide
  · rfl

#print axioms parseIntPins_count
#print axioms parseIntPins_digests
#print axioms parseIntProgram_wf
#print axioms parseIntI32DecDigits_bound
#print axioms parseIntI32Dec_bits_lt
#print axioms parseInt_program_denotation_ok
#print axioms parseInt_program_denotation_err
#print axioms parseInt_program_denotation
#print axioms parseInt_program_denotation_oob
#print axioms parseInt_program_denotation_read_fault
#print axioms witness_parseIntI32Dec_positive
#print axioms witness_parseIntI32Dec_negative
#print axioms witness_parseIntI32Dec_bounds
#print axioms witness_parseIntI32Dec_invalid
#print axioms witness_parseInt_program_positive
#print axioms witness_parseInt_program_negative
#print axioms witness_parseInt_program_overflow
#print axioms witness_parseInt_program_invalid
#print axioms witness_parseInt_program_oob
#print axioms witness_parseInt_program_uninitialized

end Zjson.Theory.ZigSubset.SourceClosure
