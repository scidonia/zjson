/-
Source-encoded closure of the pinned wall-row extern-builtin call sites:
`@memset(raw[0..before], 0)` and `@memcpy(raw[before .. before + len],
doc[0..len])` in `python/src/zigolean_fused_ext.zig`, and
`@memset(self.heads[0..], no_index)` in `python/src/zigolean_dumps.zig`.

The three statement fragments are parsed by the repository's measured Zig
parser inside a synthetic `fn __fragment() void { ... }` harness (not shipped
source), encoded into Z0 statements under a normalized span context, checked
against the recorded statements, and their Z0 programs are proved to execute
the corresponding `SliceOps.memset?` / `SliceOps.memcpy?` denotations with
concrete witnesses for both success and fault paths. The harness does not
parse `noinline`, and no source `noinline` marker is changed.

C8-C10 and the concrete witnesses use the custom start-state entry point
`call <program> ExternOracle.never 32 0 <args> { initialState with heap := h }`;
`runRaw` is never used because it fixes the empty initial heap.
-/
import Zjson.Theory.ZigSubset.SourceClosure.BuiltinMemoryClosure
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.ParserHeap

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.JsonSurface.Syntax
open Zjson.Theory.ZigSubset
open Zjson.Core (SliceDesc PtrDesc AllocId)
open Zjson.Semantics.Model

private abbrev s100 : Span := ⟨0, 100⟩

private def ebSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Pinned source statements -/

def fusedMemsetSourceText : String :=
  "    @memset(raw[0..before], 0);\n"

def fusedMemsetSha256 : String :=
  "3ace6f501b728b0384e6e385942a5f140c586577cff3ca660f80d9e9a4440545"

def fusedMemcpySourceText : String :=
  "    @memcpy(raw[before .. before + len], doc[0..len]);\n"

def fusedMemcpySha256 : String :=
  "43aa3331cfd2f343882151e4723d37b4abfac6b218cb3ceb8a17246f458eb69f"

def dumpsMemsetSourceText : String :=
  "        @memset(self.heads[0..], no_index);\n"

def dumpsMemsetSha256 : String :=
  "3ec287460c643ab507d5e475234addd64b4ac0e9698230ed742be38869a33d2e"

def externBuiltinsPins : List SourcePin :=
  [ ⟨"@memset(raw[0..before], 0)", "python/src/zigolean_fused_ext.zig",
      1479, 1479, fusedMemsetSourceText, fusedMemsetSha256⟩,
    ⟨"@memcpy(raw[before .. before + len], doc[0..len])",
      "python/src/zigolean_fused_ext.zig", 1481, 1481,
      fusedMemcpySourceText, fusedMemcpySha256⟩,
    ⟨"@memset(self.heads[0..], no_index)", "python/src/zigolean_dumps.zig",
      915, 915, dumpsMemsetSourceText, dumpsMemsetSha256⟩ ]

theorem externBuiltinsPins_count : externBuiltinsPins.length = 3 := by
  decide

private def ebDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem externBuiltinsPins_digests :
    externBuiltinsPins.all (fun p => ebDigestShape p.sha256) = true := by
  decide

#eval do
  for p in externBuiltinsPins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError
        s!"ExternBuiltins source pin missing: {p.symbol} in {p.path}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError
        s!"ExternBuiltins source pin line mismatch: {p.symbol} in {p.path}: expected {p.startLine}-{p.endLine}")
  IO.println s!"ExternBuiltins source pins: {externBuiltinsPins.length} slices, all occur verbatim at their recorded line ranges"

/-! ## Statement-fragment parsing and encoding guards -/

/-- Parse a single Zig statement wrapped in a function body and return the
single parsed statement. -/
private def parseStatementFragment?
    (src : String) : Option Zjson.JsonSurface.Syntax.Stmt :=
  match Zjson.JsonSurface.Syntax.parseExt
      ("fn __fragment() void {\n" ++ src ++ "}\n") with
  | .error _ => none
  | .ok m =>
      match m.items.toList with
      | [.fnItem (.mk _ _ _ (some (.mk stmts _)) _ _ _ _ _)] =>
          match stmts.toList with
          | [s] => some s
          | _ => none
      | _ => none

/-- Parse and encode one source statement fragment with the normalized span
context. -/
def encodeStatementFragment? (ctx : EncCtx) (src : String) : Option Stmt :=
  match parseStatementFragment? src with
  | none => none
  | some s =>
      match encodeEncBlockStmts ctx [s] with
      | .error _ => none
      | .ok stmt => some stmt

/-! ## Encoded contexts, statements, and programs -/

private def fusedMemsetCtx : EncCtx :=
  { locals := [("raw", 0, .manyPtr false Ty.u8, .const),
               ("before", 1, Ty.usize, .const)],
    spans := ebSpans }

private def fusedMemcpyCtx : EncCtx :=
  { locals := [("raw", 0, .manyPtr false Ty.u8, .const),
               ("doc", 1, .manyPtr true Ty.u8, .const),
               ("before", 2, Ty.usize, .const),
               ("len", 3, Ty.usize, .const)],
    spans := ebSpans }

def guardHeadsOffset : Nat := 12288

def guardHeadsBytes : Nat := 256

def guardHeadsElems : Nat := 128

def noIndexGlobal : GlobalDecl := ⟨"no_index", Ty.u16, 65535⟩

theorem guardNoIndexGlobal_checked :
    noIndexGlobal.value = 65535 ∧ noIndexGlobal.ty = Ty.u16 ∧
      noIndexGlobal.wf = true := by
  refine ⟨rfl, rfl, ?_⟩
  unfold noIndexGlobal GlobalDecl.wf
  decide

def guardClosureTy : Ty :=
  .strct "Guard" false
    [("ids", .array 1024 Ty.usize),
     ("links", .array 1024 Ty.u32),
     ("heads", .array guardHeadsElems Ty.u16),
     ("depth", Ty.usize)]

def guardClosureLayout : LayoutEntry :=
  { size := 12552,
    offsets := [("ids", 0), ("links", 8192), ("heads", guardHeadsOffset),
                ("depth", 12544)] }

private def dumpsMemsetCtx : EncCtx :=
  { locals := [("self", 0, .ptr false guardClosureTy, .const)],
    globals := [noIndexGlobal],
    types := [("Guard", guardClosureTy)],
    layout := [("Guard", guardClosureLayout)],
    spans := ebSpans }

def fusedMemsetStmt : Stmt :=
  .exprStmt s100
    (.builtin s100 Ty.unit .memset
      [ .subslice s100 (.slice false Ty.u8)
          (.local s100 0 (.manyPtr false Ty.u8))
          (.intLit s100 Ty.usize 0)
          (.local s100 1 Ty.usize),
        .intLit s100 Ty.u8 0 ])

def fusedMemsetFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .manyPtr false Ty.u8⟩, ⟨s100, 1, Ty.usize⟩]
    ret := Ty.unit
    body := .seq s100 fusedMemsetStmt (.ret s100 (.unitLit s100)) }

def fusedMemsetProgram : Program :=
  { funcs := [fusedMemsetFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

def fusedMemcpyDstRange : Expr :=
  .subslice s100 (.slice false Ty.u8)
    (.local s100 0 (.manyPtr false Ty.u8))
    (.local s100 2 Ty.usize)
    (.binop s100 Ty.usize .add
      (.local s100 2 Ty.usize)
      (.local s100 3 Ty.usize))

def fusedMemcpySrcRange : Expr :=
  .subslice s100 (.slice true Ty.u8)
    (.local s100 1 (.manyPtr true Ty.u8))
    (.intLit s100 Ty.usize 0)
    (.local s100 3 Ty.usize)

def fusedMemcpyStmt : Stmt :=
  .exprStmt s100
    (.builtin s100 Ty.unit .memcpy
      [fusedMemcpyDstRange, fusedMemcpySrcRange])

def fusedMemcpyFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .manyPtr false Ty.u8⟩,
               ⟨s100, 1, .manyPtr true Ty.u8⟩,
               ⟨s100, 2, Ty.usize⟩,
               ⟨s100, 3, Ty.usize⟩]
    ret := Ty.unit
    body := .seq s100 fusedMemcpyStmt (.ret s100 (.unitLit s100)) }

def fusedMemcpyProgram : Program :=
  { funcs := [fusedMemcpyFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

def dumpsMemsetSliceExpr : Expr :=
  .builtin s100 (.slice false Ty.u16) (.fieldSlice "heads")
    [.local s100 0 (.ptr false guardClosureTy),
     .intLit s100 Ty.usize 0]

def dumpsMemsetStmt : Stmt :=
  .exprStmt s100
    (.builtin s100 Ty.unit .memset
      [dumpsMemsetSliceExpr,
       .comptimeConst s100 Ty.u16 "no_index"])

def dumpsMemsetFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .ptr false guardClosureTy⟩]
    ret := Ty.unit
    body := .seq s100 dumpsMemsetStmt (.ret s100 (.unitLit s100)) }

def dumpsMemsetProgram : Program :=
  { funcs := [dumpsMemsetFunc], externs := [], asserts := [], entry := 0,
    layout := [("Guard", guardClosureLayout)],
    globals := [noIndexGlobal], tables := [] }

#guard encodeStatementFragment? fusedMemsetCtx fusedMemsetSourceText ==
  some fusedMemsetStmt

#guard encodeStatementFragment? fusedMemcpyCtx fusedMemcpySourceText ==
  some fusedMemcpyStmt

#guard encodeStatementFragment? dumpsMemsetCtx dumpsMemsetSourceText ==
  some dumpsMemsetStmt

theorem fusedMemset_program_wf : fusedMemsetProgram.wf = true := by
  decide

theorem fusedMemcpy_program_wf : fusedMemcpyProgram.wf = true := by
  decide

theorem dumpsMemset_program_wf : dumpsMemsetProgram.wf = true := by
  decide

/-! ## Stepping and slice helpers -/

private theorem sc_stmt_exprStmt (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (e : Expr) (v : Val) (st' : State)
    (he : runTask p o (F - 1) (.expr st e) = .ev (.ok v st')) :
    runTask p o F (.stmt st (.exprStmt scSpan e)) = .ex (.normal st') := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, he]

private theorem sc_expr_unitLit (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) :
    runTask p o F (.expr st (.unitLit scSpan)) =
      .ev (.ok (.scalar .unit) st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]

private theorem boundsFault?_none_of_lookup {s : Slice} {h : Heap} {a : Alloc}
    (hlook : h.lookup s.alloc = some a)
    (hstop : s.offset + s.length ≤ a.extent) :
    s.boundsFault? h = none := by
  unfold Slice.boundsFault?
  rw [hlook]
  simp [Slice.stop, hstop]

private theorem ptrSubslice_u8_zero_writable (d : PtrDesc) (n : Nat)
    (hbytes : d.elem.bytes = 1) (hconst : d.isConst = false)
    (hmax : d.offset + n ≤ SliceDesc.maxUsize) :
    PtrOps.subslice? d Ty.u8 0 n =
      .ok ⟨d.alloc, d.offset, n, .writable⟩ := by
  unfold PtrOps.subslice?
  have hsz : Ty.byteSize? Ty.u8 = some 1 := rfl
  rw [hsz]
  simp [hbytes, hconst, hmax]

private theorem ptrSubslice_u8_zero_readOnly (d : PtrDesc) (n : Nat)
    (hbytes : d.elem.bytes = 1) (hconst : d.isConst = true)
    (hmax : d.offset + n ≤ SliceDesc.maxUsize) :
    PtrOps.subslice? d Ty.u8 0 n =
      .ok ⟨d.alloc, d.offset, n, .readOnly⟩ := by
  unfold PtrOps.subslice?
  have hsz : Ty.byteSize? Ty.u8 = some 1 := rfl
  rw [hsz]
  simp [hbytes, hconst, hmax]

private theorem ptrSubslice_u8_from_writable (d : PtrDesc) (lo n : Nat)
    (hbytes : d.elem.bytes = 1) (hconst : d.isConst = false)
    (hmax : d.offset + (lo + n) ≤ SliceDesc.maxUsize) :
    PtrOps.subslice? d Ty.u8 lo (lo + n) =
      .ok ⟨d.alloc, d.offset + lo, n, .writable⟩ := by
  unfold PtrOps.subslice?
  have hsz : Ty.byteSize? Ty.u8 = some 1 := rfl
  rw [hsz]
  have hlt : ¬ (lo + n < lo) := by omega
  have hmul : d.offset + (lo + n) ≤ SliceDesc.maxUsize := hmax
  have hsub : lo + n - lo = n := by omega
  simp [hbytes, hconst, hlt, hmul, hsub]

/-! ## C8: fused `@memset(raw[0..before], 0)` denotation -/

theorem fusedMemset_program_denotation
    (raw : PtrDesc) (before : Nat) (h : Heap) (a : Alloc)
    (hbytes : raw.elem.bytes = 1)
    (hconst : raw.isConst = false)
    (hlook : h.lookup raw.alloc = some a)
    (hbound : raw.offset + before ≤ a.extent)
    (hmax : raw.offset + before ≤ SliceDesc.maxUsize)
    (hbefore : before < 2 ^ 64) :
    ∃ st' : State,
      call fusedMemsetProgram ExternOracle.never 32 0
        [.manyPtr raw Ty.u8, .scalar (.int false 64 before)]
        { initialState with heap := h } =
        .ok (.scalar .unit) st' ∧
      HeapFrame h st'.heap
        (fun id off => id = raw.alloc ∧ raw.offset ≤ off ∧
          off < raw.offset + before) ∧
      (∀ k, k < before →
        Heap.initialized st'.heap raw.alloc (raw.offset + k) = true) ∧
      (∀ k, k < before →
        st'.heap.byte? raw.alloc (raw.offset + k) = some 0) := by
  let p : Program := fusedMemsetProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := fusedMemsetFunc
  let rawVal : Val := .manyPtr raw Ty.u8
  let beforeVal : Val := .scalar (.int false 64 before)
  let s : Slice := ⟨raw.alloc, raw.offset, before, .writable⟩
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params [rawVal, beforeVal], defers := [] }
  have hlookRaw : Env.lookup stEntry.env 0 = some ⟨0, rawVal, .const⟩ := by
    simp [stEntry, st0, f, fusedMemsetFunc, rawVal, beforeVal,
      Env.ofParams, Env.lookup]
  have hlookBefore : Env.lookup stEntry.env 1 = some ⟨1, beforeVal, .const⟩ := by
    simp [stEntry, st0, f, fusedMemsetFunc, rawVal, beforeVal,
      Env.ofParams, Env.lookup]
  have hboundNone : s.boundsFault? h = none :=
    boundsFault?_none_of_lookup (s := s) (a := a) hlook (by simpa [s] using hbound)
  have hvNat : (Val.scalar (.int false 8 0) : Val).asNat? = some 0 := rfl
  have hmaxU8 : Ty.u8.maxValue? = some 255 := rfl
  have hdiv : s.length % 1 = 0 := by
    simpa [s] using Nat.mod_one before
  have hWritable : s.writable = true := by simp [Slice.writable, s]
  obtain ⟨h', hmemset, hframe, hinit, hbytespec⟩ :=
    SliceOps.memset?_spec s Ty.u8 h (.scalar (.int false 8 0))
      hboundNone hWritable rfl (by decide) hdiv hvNat hmaxU8 (by decide)
  have hsub : PtrOps.subslice? raw Ty.u8 0 before =
      .ok ⟨raw.alloc, raw.offset, before, .writable⟩ :=
    ptrSubslice_u8_zero_writable raw before hbytes hconst hmax
  have heRaw : runTask p o 26
      (.expr stEntry (.local s100 0 (.manyPtr false Ty.u8))) =
      .ev (.ok (.manyPtr raw Ty.u8) stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 0 (.manyPtr false Ty.u8)
      ⟨0, rawVal, .const⟩ hlookRaw
  have hlo : runTask p o 26
      (.expr stEntry (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stEntry) :=
    sc_expr_intLit p o 26 (by omega) stEntry Ty.usize 0
      (.scalar (.int false 64 0))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize])
  have hhi : runTask p o 26
      (.expr stEntry (.local s100 1 Ty.usize)) =
      .ev (.ok beforeVal stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 1 Ty.usize
      ⟨1, beforeVal, .const⟩ hlookBefore
  have hvl : (Val.scalar (.int false 64 0) : Val).asNat? = some 0 := rfl
  have hvh : beforeVal.asNat? = some before := rfl
  have hsubRun := runTask_expr_subslice_manyPtr p o 26
    stEntry stEntry stEntry stEntry s100 (.slice false Ty.u8)
    (.local s100 0 (.manyPtr false Ty.u8))
    (.intLit s100 Ty.usize 0) (.local s100 1 Ty.usize)
    raw Ty.u8 (.scalar (.int false 64 0)) beforeVal 0 before
    heRaw hlo hhi hvl hvh
  have hSliceEval : runTask p o 27
      (.expr stEntry
        (.subslice s100 (.slice false Ty.u8)
          (.local s100 0 (.manyPtr false Ty.u8))
          (.intLit s100 Ty.usize 0)
          (.local s100 1 Ty.usize))) =
      .ev (.ok (.slice ⟨raw.alloc, raw.offset, before, .writable⟩ Ty.u8)
        stEntry) := by
    simpa [hsub] using hsubRun
  have hzero : runTask p o 27
      (.expr stEntry (.intLit s100 Ty.u8 0)) =
      .ev (.ok (.scalar (.int false 8 0)) stEntry) :=
    sc_expr_intLit p o 27 (by omega) stEntry Ty.u8 0
      (.scalar (.int false 8 0))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8])
  have hmemsetRun := runTask_expr_memset p o 27
    stEntry stEntry stEntry s100
    (.subslice s100 (.slice false Ty.u8)
      (.local s100 0 (.manyPtr false Ty.u8))
      (.intLit s100 Ty.usize 0)
      (.local s100 1 Ty.usize))
    (.intLit s100 Ty.u8 0)
    (⟨raw.alloc, raw.offset, before, .writable⟩ : Slice) Ty.u8
    (.scalar (.int false 8 0)) hSliceEval hzero
  have hMemsetEval : runTask p o 28
      (.expr stEntry
        (.builtin s100 Ty.unit .memset
          [ .subslice s100 (.slice false Ty.u8)
              (.local s100 0 (.manyPtr false Ty.u8))
              (.intLit s100 Ty.usize 0)
              (.local s100 1 Ty.usize),
            .intLit s100 Ty.u8 0 ])) =
      .ev (.ok (.scalar .unit) { stEntry with heap := h' }) := by
    have hm : SliceOps.memset? s Ty.u8 stEntry.heap
        (.scalar (.int false 8 0)) = .ok h' := by
      simpa [s, stEntry, st0] using hmemset
    simpa [s, hm, liftAccessExcept] using hmemsetRun
  have hStmtNormal : runTask p o 29
      (.stmt stEntry fusedMemsetStmt) =
      .ex (.normal { stEntry with heap := h' }) := by
    have h := sc_stmt_exprStmt p o 29 (by omega) stEntry
      (.builtin s100 Ty.unit .memset
        [ .subslice s100 (.slice false Ty.u8)
            (.local s100 0 (.manyPtr false Ty.u8))
            (.intLit s100 Ty.usize 0)
            (.local s100 1 Ty.usize),
          .intLit s100 Ty.u8 0 ])
      (.scalar .unit) { stEntry with heap := h' } hMemsetEval
    simpa [fusedMemsetStmt, scSpan] using h
  let stEntry2 : State := { stEntry with heap := h' }
  have hRet : runTask p o 29
      (.stmt stEntry2 (.ret s100 (.unitLit s100))) =
      .ex (.returned (.scalar .unit) stEntry2) := by
    apply sc_stmt_ret p o 29 (by omega) stEntry2 (.unitLit s100)
      (.scalar .unit) stEntry2
    exact sc_expr_unitLit p o 28 (by omega) stEntry2
  have hBodySeq : runTask p o 30 (.stmt stEntry f.body) =
      .ex (.returned (.scalar .unit) stEntry2) := by
    have h := sc_stmt_seq p o 30 (by omega) stEntry
      fusedMemsetStmt (.ret s100 (.unitLit s100)) stEntry2
      (.ex (.returned (.scalar .unit) stEntry2)) hStmtNormal hRet
    simpa [f, fusedMemsetFunc, scSpan, stEntry2] using h
  have hdefers2 : stEntry2.defers = [] := by simp [stEntry2, stEntry]
  have hBlock : runTask p o 31
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned (.scalar .unit)
        { stEntry2 with defers := stEntry.defers }) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned (.scalar .unit) stEntry2) := by
      simpa [stEntry] using hBodySeq
    have h := sc_stmt_block_returned p o 31 (by omega) stEntry f.span f.body
      (.scalar .unit) stEntry2 hb hdefers2
    simpa [stEntry2] using h
  have hfunc : p.func? 0 = some f := by
    simp [p, fusedMemsetProgram, f, fusedMemsetFunc, Program.func?]
  have hlen : ([rawVal, beforeVal] : List Val).length = f.params.length := by
    simp [f, fusedMemsetFunc]
  have hty : (.scalar .unit : Val).hasTy f.ret = true := by
    simp [f, fusedMemsetFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := sc_call_returned p o 32 (by omega) 0
    [rawVal, beforeVal] st0 f (.scalar .unit)
    { stEntry2 with defers := stEntry.defers } hfunc hlen
    (by simpa [stEntry] using hBlock) hty
  let stFinal : State := { initialState with heap := h' }
  have hFinalEq :
      ({ { stEntry2 with defers := stEntry.defers } with
          env := st0.env, defers := st0.defers } : State) = stFinal := by
    simp [stFinal, stEntry2, stEntry, st0, initialState]
  have hCall : call p o 32 0 [rawVal, beforeVal] st0 =
      .ok (.scalar .unit) stFinal := by
    change (runTask p o 32 (.call 0 [rawVal, beforeVal] st0)).asRun =
      .ok (.scalar .unit) stFinal
    rw [hcall]
    simp [TaskRes.asRun, hFinalEq]
  refine ⟨stFinal, ?_, ?_, ?_, ?_⟩
  · simpa [p, o, rawVal, beforeVal, st0] using hCall
  · have hfr : HeapFrame h stFinal.heap
        (fun id off => id = s.alloc ∧ s.offset ≤ off ∧
          off < s.offset + s.length) := hframe
    simpa [stFinal, s] using hfr
  · intro k hk
    have hi : k < s.length := by simpa [s] using hk
    have hb := hinit k hi
    simpa [stFinal, s] using hb
  · intro k hk
    have hi : k < s.length / 1 := by simpa [s, Nat.div_one] using hk
    have hb := hbytespec k 0 hi (by decide)
    simpa [stFinal, s] using hb

/-! ## C9: fused `@memcpy(raw[before .. before + len], doc[0..len])` denotation -/

theorem fusedMemcpy_program_denotation
    (raw doc : PtrDesc) (before len : Nat) (h : Heap) (da sa : Alloc)
    (hbytesRaw : raw.elem.bytes = 1)
    (hbytesDoc : doc.elem.bytes = 1)
    (hconstRaw : raw.isConst = false)
    (hconstDoc : doc.isConst = true)
    (hlookRaw : h.lookup raw.alloc = some da)
    (hlookDoc : h.lookup doc.alloc = some sa)
    (hbRaw : raw.offset + before + len ≤ da.extent)
    (hbDoc : doc.offset + len ≤ sa.extent)
    (hmaxRaw : raw.offset + before + len ≤ SliceDesc.maxUsize)
    (hmaxDoc : doc.offset + len ≤ SliceDesc.maxUsize)
    (hlenBound : before + len < 2 ^ 64)
    (hdisj : Slice.disjoint
        ⟨raw.alloc, raw.offset + before, len, .writable⟩
        ⟨doc.alloc, doc.offset, len, .readOnly⟩ = true)
    (hread : ∀ k, k < len →
        Slice.readableAt (⟨doc.alloc, doc.offset, len, .readOnly⟩ : Slice) h k = true) :
    ∃ st' : State,
      call fusedMemcpyProgram ExternOracle.never 32 0
        [.manyPtr raw Ty.u8, .manyPtr doc Ty.u8,
         .scalar (.int false 64 before), .scalar (.int false 64 len)]
        { initialState with heap := h } =
        .ok (.scalar .unit) st' ∧
      HeapFrame h st'.heap
        (fun id off => id = raw.alloc ∧
          raw.offset + before ≤ off ∧
          off < raw.offset + before + len) ∧
      (∀ k, k < len →
        Heap.initialized st'.heap raw.alloc
          (raw.offset + before + k) = true) ∧
      (∀ k, k < len →
        st'.heap.byte? raw.alloc (raw.offset + before + k) =
          h.byte? doc.alloc (doc.offset + k)) := by
  let p : Program := fusedMemcpyProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := fusedMemcpyFunc
  let rawVal : Val := .manyPtr raw Ty.u8
  let docVal : Val := .manyPtr doc Ty.u8
  let beforeVal : Val := .scalar (.int false 64 before)
  let lenVal : Val := .scalar (.int false 64 len)
  let dd : Slice := ⟨raw.alloc, raw.offset + before, len, .writable⟩
  let ds : Slice := ⟨doc.alloc, doc.offset, len, .readOnly⟩
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with
      env := Env.ofParams f.params [rawVal, docVal, beforeVal, lenVal],
      defers := [] }
  have henvRaw : Env.lookup stEntry.env 0 = some ⟨0, rawVal, .const⟩ := by
    simp [stEntry, st0, f, fusedMemcpyFunc, rawVal, docVal, beforeVal,
      lenVal, Env.ofParams, Env.lookup]
  have henvDoc : Env.lookup stEntry.env 1 = some ⟨1, docVal, .const⟩ := by
    simp [stEntry, st0, f, fusedMemcpyFunc, rawVal, docVal, beforeVal,
      lenVal, Env.ofParams, Env.lookup]
  have henvBefore : Env.lookup stEntry.env 2 = some ⟨2, beforeVal, .const⟩ := by
    simp [stEntry, st0, f, fusedMemcpyFunc, rawVal, docVal, beforeVal,
      lenVal, Env.ofParams, Env.lookup]
  have henvLen : Env.lookup stEntry.env 3 = some ⟨3, lenVal, .const⟩ := by
    simp [stEntry, st0, f, fusedMemcpyFunc, rawVal, docVal, beforeVal,
      lenVal, Env.ofParams, Env.lookup]
  have hbd : dd.boundsFault? h = none :=
    boundsFault?_none_of_lookup (s := dd) (a := da) hlookRaw
      (by simpa [dd] using hbRaw)
  have hbs : ds.boundsFault? h = none :=
    boundsFault?_none_of_lookup (s := ds) (a := sa) hlookDoc
      (by simpa [ds] using hbDoc)
  have hwd : dd.writable = true := by simp [Slice.writable, dd]
  have hdiv : dd.length % 1 = 0 := by
    exact Nat.mod_one dd.length
  obtain ⟨h', hmemcpy, hframe, hbytespec⟩ :=
    SliceOps.memcpy?_spec dd ds Ty.u8 h hbd hbs hwd rfl
      (by simpa [dd, ds] using hdisj) rfl (by decide) hdiv
      (by simpa [ds] using hread)
  have hdSub : PtrOps.subslice? raw Ty.u8 before (before + len) =
      .ok ⟨raw.alloc, raw.offset + before, len, .writable⟩ :=
    ptrSubslice_u8_from_writable raw before len hbytesRaw hconstRaw
      (by omega)
  have hsSub : PtrOps.subslice? doc Ty.u8 0 len =
      .ok ⟨doc.alloc, doc.offset, len, .readOnly⟩ :=
    ptrSubslice_u8_zero_readOnly doc len hbytesDoc hconstDoc (by omega)
  have heRaw : runTask p o 26
      (.expr stEntry (.local s100 0 (.manyPtr false Ty.u8))) =
      .ev (.ok (.manyPtr raw Ty.u8) stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 0 (.manyPtr false Ty.u8)
      ⟨0, rawVal, .const⟩ henvRaw
  have heDoc : runTask p o 26
      (.expr stEntry (.local s100 1 (.manyPtr true Ty.u8))) =
      .ev (.ok (.manyPtr doc Ty.u8) stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 1 (.manyPtr true Ty.u8)
      ⟨1, docVal, .const⟩ henvDoc
  have hbeforeL : runTask p o 25
      (.expr stEntry (.local s100 2 Ty.usize)) =
      .ev (.ok beforeVal stEntry) :=
    sc_expr_local p o 25 (by omega) stEntry 2 Ty.usize
      ⟨2, beforeVal, .const⟩ henvBefore
  have hlenL : runTask p o 25
      (.expr stEntry (.local s100 3 Ty.usize)) =
      .ev (.ok lenVal stEntry) :=
    sc_expr_local p o 25 (by omega) stEntry 3 Ty.usize
      ⟨3, lenVal, .const⟩ henvLen
  have hlenX : runTask p o 26
      (.expr stEntry (.local s100 3 Ty.usize)) =
      .ev (.ok lenVal stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 3 Ty.usize
      ⟨3, lenVal, .const⟩ henvLen
  have hbeforeX : runTask p o 26
      (.expr stEntry (.local s100 2 Ty.usize)) =
      .ev (.ok beforeVal stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 2 Ty.usize
      ⟨2, beforeVal, .const⟩ henvBefore
  have hloZero : runTask p o 26
      (.expr stEntry (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stEntry) :=
    sc_expr_intLit p o 26 (by omega) stEntry Ty.usize 0
      (.scalar (.int false 64 0))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize])
  have hsum : runTask p o 26
      (.expr stEntry
        (.binop s100 Ty.usize .add
          (.local s100 2 Ty.usize)
          (.local s100 3 Ty.usize))) =
      .ev (.ok (.scalar (.int false 64 (before + len))) stEntry) :=
    sc_expr_binop p o 26 (by omega) stEntry Ty.usize .add
      (.local s100 2 Ty.usize) (.local s100 3 Ty.usize)
      beforeVal lenVal (.scalar (.int false 64 (before + len)))
      hbeforeL hlenL (sc_evalBin_add_u64 before len hlenBound)
  have hdstRun := runTask_expr_subslice_manyPtr p o 26
    stEntry stEntry stEntry stEntry s100 (.slice false Ty.u8)
    (.local s100 0 (.manyPtr false Ty.u8))
    (.local s100 2 Ty.usize)
    (.binop s100 Ty.usize .add
      (.local s100 2 Ty.usize) (.local s100 3 Ty.usize))
    raw Ty.u8 beforeVal (.scalar (.int false 64 (before + len)))
    before (before + len) heRaw hbeforeX hsum rfl rfl
  have hDstEval : runTask p o 27
      (.expr stEntry
        (.subslice s100 (.slice false Ty.u8)
          (.local s100 0 (.manyPtr false Ty.u8))
          (.local s100 2 Ty.usize)
          (.binop s100 Ty.usize .add
            (.local s100 2 Ty.usize) (.local s100 3 Ty.usize)))) =
      .ev (.ok (.slice ⟨raw.alloc, raw.offset + before, len, .writable⟩ Ty.u8)
        stEntry) := by
    simpa [hdSub] using hdstRun
  have hsrcRun := runTask_expr_subslice_manyPtr p o 26
    stEntry stEntry stEntry stEntry s100 (.slice true Ty.u8)
    (.local s100 1 (.manyPtr true Ty.u8))
    (.intLit s100 Ty.usize 0)
    (.local s100 3 Ty.usize)
    doc Ty.u8 (.scalar (.int false 64 0)) lenVal 0 len
    heDoc hloZero hlenX rfl rfl
  have hSrcEval : runTask p o 27
      (.expr stEntry
        (.subslice s100 (.slice true Ty.u8)
          (.local s100 1 (.manyPtr true Ty.u8))
          (.intLit s100 Ty.usize 0)
          (.local s100 3 Ty.usize))) =
      .ev (.ok (.slice ⟨doc.alloc, doc.offset, len, .readOnly⟩ Ty.u8)
        stEntry) := by
    simpa [hsSub] using hsrcRun
  have hmemcpyRun := runTask_expr_memcpy p o 27
    stEntry stEntry stEntry s100
    (.subslice s100 (.slice false Ty.u8)
      (.local s100 0 (.manyPtr false Ty.u8))
      (.local s100 2 Ty.usize)
      (.binop s100 Ty.usize .add
        (.local s100 2 Ty.usize) (.local s100 3 Ty.usize)))
    (.subslice s100 (.slice true Ty.u8)
      (.local s100 1 (.manyPtr true Ty.u8))
      (.intLit s100 Ty.usize 0)
      (.local s100 3 Ty.usize))
    dd ds Ty.u8 Ty.u8 hDstEval hSrcEval rfl
  have hExprEval : runTask p o 28
      (.expr stEntry
        (.builtin s100 Ty.unit .memcpy
          [ .subslice s100 (.slice false Ty.u8)
              (.local s100 0 (.manyPtr false Ty.u8))
              (.local s100 2 Ty.usize)
              (.binop s100 Ty.usize .add
                (.local s100 2 Ty.usize) (.local s100 3 Ty.usize)),
            .subslice s100 (.slice true Ty.u8)
              (.local s100 1 (.manyPtr true Ty.u8))
              (.intLit s100 Ty.usize 0)
              (.local s100 3 Ty.usize) ])) =
      .ev (.ok (.scalar .unit) { stEntry with heap := h' }) := by
    have hm : SliceOps.memcpy? dd ds Ty.u8 stEntry.heap = .ok h' := by
      simpa [dd, ds, stEntry, st0] using hmemcpy
    have hrun := hmemcpyRun
    simpa [dd, ds, hm, liftAccessExcept] using hrun
  have hStmtNormal : runTask p o 29
      (.stmt stEntry fusedMemcpyStmt) =
      .ex (.normal { stEntry with heap := h' }) := by
    have h := sc_stmt_exprStmt p o 29 (by omega) stEntry
      (.builtin s100 Ty.unit .memcpy
        [ .subslice s100 (.slice false Ty.u8)
            (.local s100 0 (.manyPtr false Ty.u8))
            (.local s100 2 Ty.usize)
            (.binop s100 Ty.usize .add
              (.local s100 2 Ty.usize) (.local s100 3 Ty.usize)),
          .subslice s100 (.slice true Ty.u8)
            (.local s100 1 (.manyPtr true Ty.u8))
            (.intLit s100 Ty.usize 0)
            (.local s100 3 Ty.usize) ])
      (.scalar .unit) { stEntry with heap := h' } hExprEval
    simpa [fusedMemcpyStmt, fusedMemcpyDstRange, fusedMemcpySrcRange, scSpan]
      using h
  let stEntry2 : State := { stEntry with heap := h' }
  have hRet : runTask p o 29
      (.stmt stEntry2 (.ret s100 (.unitLit s100))) =
      .ex (.returned (.scalar .unit) stEntry2) := by
    apply sc_stmt_ret p o 29 (by omega) stEntry2 (.unitLit s100)
      (.scalar .unit) stEntry2
    exact sc_expr_unitLit p o 28 (by omega) stEntry2
  have hBodySeq : runTask p o 30 (.stmt stEntry f.body) =
      .ex (.returned (.scalar .unit) stEntry2) := by
    have h := sc_stmt_seq p o 30 (by omega) stEntry
      fusedMemcpyStmt (.ret s100 (.unitLit s100)) stEntry2
      (.ex (.returned (.scalar .unit) stEntry2)) hStmtNormal hRet
    simpa [f, fusedMemcpyFunc, scSpan, stEntry2] using h
  have hdefers2 : stEntry2.defers = [] := by simp [stEntry2, stEntry]
  have hBlock : runTask p o 31
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned (.scalar .unit)
        { stEntry2 with defers := stEntry.defers }) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned (.scalar .unit) stEntry2) := by
      simpa [stEntry] using hBodySeq
    have h := sc_stmt_block_returned p o 31 (by omega) stEntry f.span f.body
      (.scalar .unit) stEntry2 hb hdefers2
    simpa [stEntry2] using h
  have hfunc : p.func? 0 = some f := by
    simp [p, fusedMemcpyProgram, f, fusedMemcpyFunc, Program.func?]
  have hlen : ([rawVal, docVal, beforeVal, lenVal] : List Val).length =
      f.params.length := by
    simp [f, fusedMemcpyFunc]
  have hty : (.scalar .unit : Val).hasTy f.ret = true := by
    simp [f, fusedMemcpyFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := sc_call_returned p o 32 (by omega) 0
    [rawVal, docVal, beforeVal, lenVal] st0 f (.scalar .unit)
    { stEntry2 with defers := stEntry.defers } hfunc hlen
    (by simpa [stEntry] using hBlock) hty
  let stFinal : State := { initialState with heap := h' }
  have hFinalEq :
      ({ { stEntry2 with defers := stEntry.defers } with
          env := st0.env, defers := st0.defers } : State) = stFinal := by
    simp [stFinal, stEntry2, stEntry, st0, initialState]
  have hCall : call p o 32 0 [rawVal, docVal, beforeVal, lenVal] st0 =
      .ok (.scalar .unit) stFinal := by
    change (runTask p o 32
      (.call 0 [rawVal, docVal, beforeVal, lenVal] st0)).asRun =
      .ok (.scalar .unit) stFinal
    rw [hcall]
    simp [TaskRes.asRun, hFinalEq]
  refine ⟨stFinal, ?_, ?_, ?_, ?_⟩
  · simpa [p, o, rawVal, docVal, beforeVal, lenVal, st0] using hCall
  · have hfr : HeapFrame h stFinal.heap
        (fun id off => id = dd.alloc ∧ dd.offset ≤ off ∧
          off < dd.offset + dd.length) := hframe
    simpa [stFinal, dd] using hfr
  · intro k hk
    have hk' : k < dd.length := by simpa [dd] using hk
    have hb := (hbytespec k hk').2
    simpa [stFinal, dd] using hb
  · intro k hk
    have hk' : k < dd.length := by simpa [dd] using hk
    have hb := (hbytespec k hk').1
    simpa [stFinal, dd, ds] using hb

/-! ## C10: dumps `@memset(self.heads[0..], no_index)` denotation -/

theorem evalFieldSlice_guard_heads
    (p : Program) (self : PtrDesc)
    (hlay : p.layout.lookup "Guard" = some guardClosureLayout)
    (hconst : self.isConst = false)
    (hmax : self.offset + 12544 ≤ SliceDesc.maxUsize) :
    evalFieldSlice p self guardClosureTy "heads" (.slice false Ty.u16) 0 none =
      .ok (.slice ⟨self.alloc, self.offset + 12288, 256, .writable⟩ Ty.u16) := by
  have hty : ((.slice false Ty.u16 : Ty) ==
      (.slice false Ty.u16 : Ty)) = true :=
    ty_beq_self _
  have hslot : 12288 + 128 * 2 ≤ guardClosureLayout.size := by decide
  have hnotmax : ¬ (self.offset + 12288 + 128 * 2 > SliceDesc.maxUsize) := by
    omega
  unfold evalFieldSlice
  simp [guardClosureTy, guardClosureLayout, hlay, lookupPair?, Ty.byteSize?,
    hty, hslot, hconst, hnotmax, guardHeadsOffset, guardHeadsElems]

theorem dumpsMemset_program_denotation
    (self : PtrDesc) (h : Heap) (a : Alloc)
    (hconst : self.isConst = false)
    (hlook : h.lookup self.alloc = some a)
    (hbound : self.offset + 12544 ≤ a.extent)
    (hmax : self.offset + 12544 ≤ SliceDesc.maxUsize) :
    ∃ st' : State,
      call dumpsMemsetProgram ExternOracle.never 32 0
        [.singlePtr self guardClosureTy]
        { initialState with heap := h } =
        .ok (.scalar .unit) st' ∧
      HeapFrame h st'.heap
        (fun id off => id = self.alloc ∧
          self.offset + 12288 ≤ off ∧
          off < self.offset + 12288 + 256) ∧
      (∀ k, k < 256 →
        Heap.initialized st'.heap self.alloc
          (self.offset + 12288 + k) = true) ∧
      (∀ k, k < 256 →
        st'.heap.byte? self.alloc (self.offset + 12288 + k) =
          some (0xFF : UInt8)) ∧
      (∀ i, i < guardHeadsElems →
        st'.heap.byte? self.alloc (self.offset + guardHeadsOffset + 2 * i) =
            some (0xFF : UInt8) ∧
        st'.heap.byte? self.alloc
            (self.offset + guardHeadsOffset + 2 * i + 1) =
            some (0xFF : UInt8)) := by
  let p : Program := dumpsMemsetProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := dumpsMemsetFunc
  let selfVal : Val := .singlePtr self guardClosureTy
  let noIndexVal : Val := .scalar (.int false 16 65535)
  let sd : Slice := ⟨self.alloc, self.offset + 12288, 256, .writable⟩
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params [selfVal], defers := [] }
  have henvSelf : Env.lookup stEntry.env 0 =
      some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, st0, f, dumpsMemsetFunc, selfVal, Env.ofParams,
      Env.lookup]
  have hlay : p.layout.lookup "Guard" = some guardClosureLayout := by
    simp [p, dumpsMemsetProgram, LayoutTable.lookup, lookupPair?]
  have hbd : sd.boundsFault? h = none :=
    boundsFault?_none_of_lookup (s := sd) (a := a) hlook (by
      simp [sd]
      omega)
  have hwd : sd.writable = true := by simp [Slice.writable, sd]
  have hdiv : sd.length % 2 = 0 := by simp [sd]
  have hvNat : noIndexVal.asNat? = some 65535 := rfl
  have hmaxU16 : Ty.u16.maxValue? = some 65535 := rfl
  obtain ⟨h', hmemset, hframe, hinit, hbytespec⟩ :=
    SliceOps.memset?_spec sd Ty.u16 h noIndexVal hbd hwd rfl (by decide)
      hdiv hvNat hmaxU16 (by decide)
  have heSelf : runTask p o 26
      (.expr stEntry (.local s100 0 (.ptr false guardClosureTy))) =
      .ev (.ok (.singlePtr self guardClosureTy) stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 0 (.ptr false guardClosureTy)
      ⟨0, selfVal, .const⟩ henvSelf
  have hloSlice : runTask p o 26
      (.expr stEntry (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stEntry) :=
    sc_expr_intLit p o 26 (by omega) stEntry Ty.usize 0
      (.scalar (.int false 64 0))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize])
  have hfield := runTask_expr_fieldSlice_open p o 26
    stEntry stEntry stEntry s100 (.slice false Ty.u16)
    (.local s100 0 (.ptr false guardClosureTy))
    (.intLit s100 Ty.usize 0) "heads" self guardClosureTy
    (.scalar (.int false 64 0)) 0 heSelf hloSlice rfl
  have hfieldVal := evalFieldSlice_guard_heads p self hlay hconst hmax
  have hSliceEval : runTask p o 27
      (.expr stEntry dumpsMemsetSliceExpr) =
      .ev (.ok (.slice sd Ty.u16) stEntry) := by
    have hrun := hfield
    rw [hfieldVal] at hrun
    simpa [dumpsMemsetSliceExpr, sd] using hrun
  have hfindGlobal : p.globals.find? (fun d => d.name == "no_index") =
      some noIndexGlobal := by
    simp [p, dumpsMemsetProgram, noIndexGlobal]
  have hvalGlobal : Val.ofIntAt? noIndexGlobal.ty noIndexGlobal.value =
      some noIndexVal := by
    rw [guardNoIndexGlobal_checked.2.1, guardNoIndexGlobal_checked.1]
    simp [noIndexVal, Val.ofIntAt?, SVal.ofIntAt?, Ty.u16]
  have hConstEval : runTask p o 27
      (.expr stEntry (.comptimeConst s100 Ty.u16 "no_index")) =
      .ev (.ok noIndexVal stEntry) :=
    sc_expr_comptimeConst p o 27 (by omega) stEntry Ty.u16 "no_index"
      noIndexGlobal noIndexVal hfindGlobal guardNoIndexGlobal_checked.2.1
      hvalGlobal
  have hmemsetRun := runTask_expr_memset p o 27
    stEntry stEntry stEntry s100 dumpsMemsetSliceExpr
    (.comptimeConst s100 Ty.u16 "no_index") sd Ty.u16 noIndexVal
    hSliceEval hConstEval
  have hExprEval : runTask p o 28
      (.expr stEntry
        (.builtin s100 Ty.unit .memset
          [dumpsMemsetSliceExpr,
           .comptimeConst s100 Ty.u16 "no_index"])) =
      .ev (.ok (.scalar .unit) { stEntry with heap := h' }) := by
    have hm : SliceOps.memset? sd Ty.u16 stEntry.heap noIndexVal =
        .ok h' := by
      simpa [sd, stEntry, st0] using hmemset
    simpa [sd, hm, liftAccessExcept] using hmemsetRun
  have hStmtNormal : runTask p o 29
      (.stmt stEntry dumpsMemsetStmt) =
      .ex (.normal { stEntry with heap := h' }) := by
    have h := sc_stmt_exprStmt p o 29 (by omega) stEntry
      (.builtin s100 Ty.unit .memset
        [dumpsMemsetSliceExpr,
         .comptimeConst s100 Ty.u16 "no_index"])
      (.scalar .unit) { stEntry with heap := h' } hExprEval
    simpa [dumpsMemsetStmt, dumpsMemsetSliceExpr, scSpan] using h
  let stEntry2 : State := { stEntry with heap := h' }
  have hRet : runTask p o 29
      (.stmt stEntry2 (.ret s100 (.unitLit s100))) =
      .ex (.returned (.scalar .unit) stEntry2) := by
    apply sc_stmt_ret p o 29 (by omega) stEntry2 (.unitLit s100)
      (.scalar .unit) stEntry2
    exact sc_expr_unitLit p o 28 (by omega) stEntry2
  have hBodySeq : runTask p o 30 (.stmt stEntry f.body) =
      .ex (.returned (.scalar .unit) stEntry2) := by
    have h := sc_stmt_seq p o 30 (by omega) stEntry
      dumpsMemsetStmt (.ret s100 (.unitLit s100)) stEntry2
      (.ex (.returned (.scalar .unit) stEntry2)) hStmtNormal hRet
    simpa [f, dumpsMemsetFunc, scSpan, stEntry2] using h
  have hdefers2 : stEntry2.defers = [] := by simp [stEntry2, stEntry]
  have hBlock : runTask p o 31
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned (.scalar .unit)
        { stEntry2 with defers := stEntry.defers }) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned (.scalar .unit) stEntry2) := by
      simpa [stEntry] using hBodySeq
    have h := sc_stmt_block_returned p o 31 (by omega) stEntry f.span f.body
      (.scalar .unit) stEntry2 hb hdefers2
    simpa [stEntry2] using h
  have hfunc : p.func? 0 = some f := by
    simp [p, dumpsMemsetProgram, f, dumpsMemsetFunc, Program.func?]
  have hlen : ([selfVal] : List Val).length = f.params.length := by
    simp [f, dumpsMemsetFunc]
  have hty : (.scalar .unit : Val).hasTy f.ret = true := by
    simp [f, dumpsMemsetFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := sc_call_returned p o 32 (by omega) 0
    [selfVal] st0 f (.scalar .unit)
    { stEntry2 with defers := stEntry.defers } hfunc hlen
    (by simpa [stEntry] using hBlock) hty
  let stFinal : State := { initialState with heap := h' }
  have hFinalEq :
      ({ { stEntry2 with defers := stEntry.defers } with
          env := st0.env, defers := st0.defers } : State) = stFinal := by
    simp [stFinal, stEntry2, stEntry, st0, initialState]
  have hCall : call p o 32 0 [selfVal] st0 =
      .ok (.scalar .unit) stFinal := by
    change (runTask p o 32 (.call 0 [selfVal] st0)).asRun =
      .ok (.scalar .unit) stFinal
    rw [hcall]
    simp [TaskRes.asRun, hFinalEq]
  have hbytesK : ∀ k, k < guardHeadsBytes →
      stFinal.heap.byte? self.alloc
        (self.offset + guardHeadsOffset + k) = some (0xFF : UInt8) := by
    intro k hk
    have hk' : k < sd.length := by simpa [sd, guardHeadsBytes] using hk
    have hkdiv : k / 2 < guardHeadsElems :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by
        simp [guardHeadsElems, guardHeadsBytes] at hk ⊢
        omega)
    have hkmod : k % 2 < 2 := Nat.mod_lt k (by decide)
    have hb := hbytespec (k / 2) (k % 2)
      (by simpa [sd, guardHeadsElems] using hkdiv) hkmod
    have hdm : (k / 2) * 2 + k % 2 = k := by
      have h := Nat.div_add_mod k 2
      rw [Nat.mul_comm] at h
      exact h
    have hidx : sd.offset + (k / 2) * 2 + k % 2 =
        self.offset + guardHeadsOffset + k := by
      simp [sd, guardHeadsOffset]
      omega
    have hval : UInt8.ofNat (Nat.shiftRight 65535 (8 * (k % 2))) =
        (0xFF : UInt8) := by
      have hj01 : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hj01 with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    rw [hidx, hval] at hb
    simpa [stFinal, sd] using hb
  refine ⟨stFinal, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p, o, selfVal, st0] using hCall
  · have hfr : HeapFrame h stFinal.heap
        (fun id off => id = sd.alloc ∧ sd.offset ≤ off ∧
          off < sd.offset + sd.length) := hframe
    simpa [stFinal, sd] using hfr
  · intro k hk
    have hk' : k < sd.length := by simpa [sd] using hk
    have hb := hinit k hk'
    simpa [stFinal, sd] using hb
  · intro k hk
    have hb := hbytesK k (by simpa [guardHeadsBytes] using hk)
    simpa [guardHeadsOffset] using hb
  · intro i hi
    have hi128 : i < 128 := by simpa [guardHeadsElems] using hi
    have h0 : 2 * i < guardHeadsBytes := by
      change 2 * i < 256
      omega
    have h1 : 2 * i + 1 < guardHeadsBytes := by
      change 2 * i + 1 < 256
      omega
    have hb0 := hbytesK (2 * i) h0
    have hb1 := hbytesK (2 * i + 1) h1
    constructor
    · simpa [guardHeadsOffset] using hb0
    · simpa [guardHeadsOffset, Nat.add_assoc] using hb1

/-! ## Fault-stepping helpers and program fault reductions -/

private theorem sc_stmt_exprStmt_faulted (p : Program) (o : ExternOracle)
    (F : Nat) (hF : 1 ≤ F) (st : State) (e : Expr) (fault : SemFault)
    (he : runTask p o (F - 1) (.expr st e) = .ev (.fault fault)) :
    runTask p o F (.stmt st (.exprStmt scSpan e)) =
      .ex (.faulted fault) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, he]

private theorem sc_stmt_seq_faulted (p : Program) (o : ExternOracle)
    (F : Nat) (hF : 1 ≤ F) (st : State) (a b : Stmt) (fault : SemFault)
    (ha : runTask p o (F - 1) (.stmt st a) = .ex (.faulted fault)) :
    runTask p o F (.stmt st (.seq scSpan a b)) =
      .ex (.faulted fault) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem sc_stmt_block_faulted (p : Program) (o : ExternOracle)
    (F : Nat) (hF : 2 ≤ F) (st : State) (sp : Span) (body : Stmt)
    (fault : SemFault)
    (hbody : runTask p o (F - 1)
        (.stmt { st with defers := [] } body) = .ex (.faulted fault)) :
    runTask p o F (.stmt st (.block sp body)) = .ex (.faulted fault) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  have hbodyK : runTask p o K
      (.stmt { st with defers := [] } body) = .ex (.faulted fault) := by
    simpa using hbody
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbodyK]

private theorem sc_call_faulted (p : Program) (o : ExternOracle)
    (F : Nat) (hF : 1 ≤ F) (fid : Nat) (args : List Val) (st : State)
    (fn : Func) (fault : SemFault)
    (hfunc : p.func? fid = some fn)
    (hlen : args.length = fn.params.length)
    (hbody : runTask p o (F - 1)
        (.stmt { st with env := Env.ofParams fn.params args, defers := [] }
          (Stmt.block fn.span fn.body)) = .ex (.faulted fault)) :
    runTask p o F (.call fid args st) = .run (.fault fault) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody]

private theorem runTask_expr_memset_arg_fault (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (d v : Expr) (fault : SemFault)
    (hd : runTask p o fuel (.expr st d) = .ev (.fault fault)) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s Ty.unit .memset [d, v])) =
      .ev (.fault fault) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hd]

private theorem fusedMemset_program_fault
    (raw : PtrDesc) (before : Nat) (h : Heap) (s : Slice) (fault : SemFault)
    (hbytes : raw.elem.bytes = 1)
    (hsub : PtrOps.subslice? raw Ty.u8 0 before = .ok s)
    (hbefore : before < 2 ^ 64)
    (hm : liftAccessExcept
        (SliceOps.memset? s Ty.u8 h (.scalar (.int false 8 0))) =
        .error fault) :
    call fusedMemsetProgram ExternOracle.never 32 0
      [.manyPtr raw Ty.u8, .scalar (.int false 64 before)]
      { initialState with heap := h } = .fault fault := by
  let p : Program := fusedMemsetProgram
  let o : ExternOracle := ExternOracle.never
  let fn : Func := fusedMemsetFunc
  let rawVal : Val := .manyPtr raw Ty.u8
  let beforeVal : Val := .scalar (.int false 64 before)
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with
      env := Env.ofParams fn.params [rawVal, beforeVal],
      defers := [] }
  have henvRaw : Env.lookup stEntry.env 0 = some ⟨0, rawVal, .const⟩ := by
    simp [stEntry, st0, fn, fusedMemsetFunc, rawVal, beforeVal,
      Env.ofParams, Env.lookup]
  have henvBefore : Env.lookup stEntry.env 1 =
      some ⟨1, beforeVal, .const⟩ := by
    simp [stEntry, st0, fn, fusedMemsetFunc, rawVal, beforeVal,
      Env.ofParams, Env.lookup]
  have heRaw : runTask p o 26
      (.expr stEntry (.local s100 0 (.manyPtr false Ty.u8))) =
      .ev (.ok (.manyPtr raw Ty.u8) stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 0 (.manyPtr false Ty.u8)
      ⟨0, rawVal, .const⟩ henvRaw
  have hlo : runTask p o 26
      (.expr stEntry (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stEntry) :=
    sc_expr_intLit p o 26 (by omega) stEntry Ty.usize 0
      (.scalar (.int false 64 0))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize])
  have hhi : runTask p o 26
      (.expr stEntry (.local s100 1 Ty.usize)) =
      .ev (.ok beforeVal stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 1 Ty.usize
      ⟨1, beforeVal, .const⟩ henvBefore
  have hsubRun := runTask_expr_subslice_manyPtr p o 26
    stEntry stEntry stEntry stEntry s100 (.slice false Ty.u8)
    (.local s100 0 (.manyPtr false Ty.u8))
    (.intLit s100 Ty.usize 0) (.local s100 1 Ty.usize)
    raw Ty.u8 (.scalar (.int false 64 0)) beforeVal 0 before
    heRaw hlo hhi rfl rfl
  have hSliceEval : runTask p o 27
      (.expr stEntry
        (.subslice s100 (.slice false Ty.u8)
          (.local s100 0 (.manyPtr false Ty.u8))
          (.intLit s100 Ty.usize 0)
          (.local s100 1 Ty.usize))) =
      .ev (.ok (.slice s Ty.u8) stEntry) := by
    simpa [hsub] using hsubRun
  have hzero : runTask p o 27
      (.expr stEntry (.intLit s100 Ty.u8 0)) =
      .ev (.ok (.scalar (.int false 8 0)) stEntry) :=
    sc_expr_intLit p o 27 (by omega) stEntry Ty.u8 0
      (.scalar (.int false 8 0))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8])
  have hm' : liftAccessExcept
      (SliceOps.memset? s Ty.u8 stEntry.heap (.scalar (.int false 8 0))) =
      .error fault := by
    simpa [stEntry, st0] using hm
  have hExprEval : runTask p o 28
      (.expr stEntry
        (.builtin s100 Ty.unit .memset
          [ .subslice s100 (.slice false Ty.u8)
              (.local s100 0 (.manyPtr false Ty.u8))
              (.intLit s100 Ty.usize 0)
              (.local s100 1 Ty.usize),
            .intLit s100 Ty.u8 0 ])) =
      .ev (.fault fault) := by
    have hrun := runTask_expr_memset p o 27
      stEntry stEntry stEntry s100
      (.subslice s100 (.slice false Ty.u8)
        (.local s100 0 (.manyPtr false Ty.u8))
        (.intLit s100 Ty.usize 0)
        (.local s100 1 Ty.usize))
      (.intLit s100 Ty.u8 0) s Ty.u8
      (.scalar (.int false 8 0)) hSliceEval hzero
    simpa [hm'] using hrun
  have hStmtFault : runTask p o 29
      (.stmt stEntry fusedMemsetStmt) = .ex (.faulted fault) := by
    have h := sc_stmt_exprStmt_faulted p o 29 (by omega) stEntry
      (.builtin s100 Ty.unit .memset
        [ .subslice s100 (.slice false Ty.u8)
            (.local s100 0 (.manyPtr false Ty.u8))
            (.intLit s100 Ty.usize 0)
            (.local s100 1 Ty.usize),
          .intLit s100 Ty.u8 0 ])
      fault hExprEval
    simpa [fusedMemsetStmt, scSpan] using h
  have hBodySeq : runTask p o 30 (.stmt stEntry fn.body) =
      .ex (.faulted fault) := by
    have h := sc_stmt_seq_faulted p o 30 (by omega) stEntry
      fusedMemsetStmt (.ret s100 (.unitLit s100)) fault hStmtFault
    simpa [fn, fusedMemsetFunc, scSpan] using h
  have hBlock : runTask p o 31
      (.stmt stEntry (Stmt.block fn.span fn.body)) =
      .ex (.faulted fault) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } fn.body) =
        .ex (.faulted fault) := by
      simpa [stEntry] using hBodySeq
    exact sc_stmt_block_faulted p o 31 (by omega) stEntry fn.span fn.body
      fault hb
  have hfunc : p.func? 0 = some fn := by
    simp [p, fusedMemsetProgram, fn, fusedMemsetFunc, Program.func?]
  have hlen : ([rawVal, beforeVal] : List Val).length =
      fn.params.length := by
    simp [fn, fusedMemsetFunc]
  have hcall := sc_call_faulted p o 32 (by omega) 0
    [rawVal, beforeVal] st0 fn fault hfunc hlen
    (by simpa [stEntry] using hBlock)
  have hres : call p o 32 0 [rawVal, beforeVal] st0 = .fault fault := by
    change (runTask p o 32 (.call 0 [rawVal, beforeVal] st0)).asRun =
      .fault fault
    rw [hcall]
    rfl
  simpa [p, o, rawVal, beforeVal, st0] using hres

private theorem fusedMemcpy_program_fault
    (raw doc : PtrDesc) (before len : Nat) (h : Heap)
    (dd ds : Slice) (fault : SemFault)
    (hsubD : PtrOps.subslice? raw Ty.u8 before (before + len) = .ok dd)
    (hsubS : PtrOps.subslice? doc Ty.u8 0 len = .ok ds)
    (hlenBound : before + len < 2 ^ 64)
    (hm : liftAccessExcept (SliceOps.memcpy? dd ds Ty.u8 h) = .error fault) :
    call fusedMemcpyProgram ExternOracle.never 32 0
      [.manyPtr raw Ty.u8, .manyPtr doc Ty.u8,
       .scalar (.int false 64 before), .scalar (.int false 64 len)]
      { initialState with heap := h } = .fault fault := by
  let p : Program := fusedMemcpyProgram
  let o : ExternOracle := ExternOracle.never
  let fn : Func := fusedMemcpyFunc
  let rawVal : Val := .manyPtr raw Ty.u8
  let docVal : Val := .manyPtr doc Ty.u8
  let beforeVal : Val := .scalar (.int false 64 before)
  let lenVal : Val := .scalar (.int false 64 len)
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with
      env := Env.ofParams fn.params [rawVal, docVal, beforeVal, lenVal],
      defers := [] }
  have henvRaw : Env.lookup stEntry.env 0 = some ⟨0, rawVal, .const⟩ := by
    simp [stEntry, st0, fn, fusedMemcpyFunc, rawVal, docVal, beforeVal,
      lenVal, Env.ofParams, Env.lookup]
  have henvDoc : Env.lookup stEntry.env 1 = some ⟨1, docVal, .const⟩ := by
    simp [stEntry, st0, fn, fusedMemcpyFunc, rawVal, docVal, beforeVal,
      lenVal, Env.ofParams, Env.lookup]
  have henvBefore : Env.lookup stEntry.env 2 =
      some ⟨2, beforeVal, .const⟩ := by
    simp [stEntry, st0, fn, fusedMemcpyFunc, rawVal, docVal, beforeVal,
      lenVal, Env.ofParams, Env.lookup]
  have henvLen : Env.lookup stEntry.env 3 = some ⟨3, lenVal, .const⟩ := by
    simp [stEntry, st0, fn, fusedMemcpyFunc, rawVal, docVal, beforeVal,
      lenVal, Env.ofParams, Env.lookup]
  have heRaw : runTask p o 26
      (.expr stEntry (.local s100 0 (.manyPtr false Ty.u8))) =
      .ev (.ok (.manyPtr raw Ty.u8) stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 0 (.manyPtr false Ty.u8)
      ⟨0, rawVal, .const⟩ henvRaw
  have heDoc : runTask p o 26
      (.expr stEntry (.local s100 1 (.manyPtr true Ty.u8))) =
      .ev (.ok (.manyPtr doc Ty.u8) stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 1 (.manyPtr true Ty.u8)
      ⟨1, docVal, .const⟩ henvDoc
  have hbeforeL : runTask p o 25
      (.expr stEntry (.local s100 2 Ty.usize)) =
      .ev (.ok beforeVal stEntry) :=
    sc_expr_local p o 25 (by omega) stEntry 2 Ty.usize
      ⟨2, beforeVal, .const⟩ henvBefore
  have hlenL : runTask p o 25
      (.expr stEntry (.local s100 3 Ty.usize)) =
      .ev (.ok lenVal stEntry) :=
    sc_expr_local p o 25 (by omega) stEntry 3 Ty.usize
      ⟨3, lenVal, .const⟩ henvLen
  have hlenX : runTask p o 26
      (.expr stEntry (.local s100 3 Ty.usize)) =
      .ev (.ok lenVal stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 3 Ty.usize
      ⟨3, lenVal, .const⟩ henvLen
  have hbeforeX : runTask p o 26
      (.expr stEntry (.local s100 2 Ty.usize)) =
      .ev (.ok beforeVal stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 2 Ty.usize
      ⟨2, beforeVal, .const⟩ henvBefore
  have hloZero : runTask p o 26
      (.expr stEntry (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stEntry) :=
    sc_expr_intLit p o 26 (by omega) stEntry Ty.usize 0
      (.scalar (.int false 64 0))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize])
  have hsum : runTask p o 26
      (.expr stEntry
        (.binop s100 Ty.usize .add
          (.local s100 2 Ty.usize)
          (.local s100 3 Ty.usize))) =
      .ev (.ok (.scalar (.int false 64 (before + len))) stEntry) :=
    sc_expr_binop p o 26 (by omega) stEntry Ty.usize .add
      (.local s100 2 Ty.usize) (.local s100 3 Ty.usize)
      beforeVal lenVal (.scalar (.int false 64 (before + len)))
      hbeforeL hlenL (sc_evalBin_add_u64 before len hlenBound)
  have hdstRun := runTask_expr_subslice_manyPtr p o 26
    stEntry stEntry stEntry stEntry s100 (.slice false Ty.u8)
    (.local s100 0 (.manyPtr false Ty.u8))
    (.local s100 2 Ty.usize)
    (.binop s100 Ty.usize .add
      (.local s100 2 Ty.usize) (.local s100 3 Ty.usize))
    raw Ty.u8 beforeVal (.scalar (.int false 64 (before + len)))
    before (before + len) heRaw hbeforeX hsum rfl rfl
  have hDstEval : runTask p o 27
      (.expr stEntry
        (.subslice s100 (.slice false Ty.u8)
          (.local s100 0 (.manyPtr false Ty.u8))
          (.local s100 2 Ty.usize)
          (.binop s100 Ty.usize .add
            (.local s100 2 Ty.usize) (.local s100 3 Ty.usize)))) =
      .ev (.ok (.slice dd Ty.u8) stEntry) := by
    simpa [hsubD] using hdstRun
  have hsrcRun := runTask_expr_subslice_manyPtr p o 26
    stEntry stEntry stEntry stEntry s100 (.slice true Ty.u8)
    (.local s100 1 (.manyPtr true Ty.u8))
    (.intLit s100 Ty.usize 0)
    (.local s100 3 Ty.usize)
    doc Ty.u8 (.scalar (.int false 64 0)) lenVal 0 len
    heDoc hloZero hlenX rfl rfl
  have hSrcEval : runTask p o 27
      (.expr stEntry
        (.subslice s100 (.slice true Ty.u8)
          (.local s100 1 (.manyPtr true Ty.u8))
          (.intLit s100 Ty.usize 0)
          (.local s100 3 Ty.usize))) =
      .ev (.ok (.slice ds Ty.u8) stEntry) := by
    simpa [hsubS] using hsrcRun
  have hm' : liftAccessExcept (SliceOps.memcpy? dd ds Ty.u8 stEntry.heap) =
      .error fault := by
    simpa [stEntry, st0] using hm
  have hExprEval : runTask p o 28
      (.expr stEntry
        (.builtin s100 Ty.unit .memcpy
          [ .subslice s100 (.slice false Ty.u8)
              (.local s100 0 (.manyPtr false Ty.u8))
              (.local s100 2 Ty.usize)
              (.binop s100 Ty.usize .add
                (.local s100 2 Ty.usize) (.local s100 3 Ty.usize)),
            .subslice s100 (.slice true Ty.u8)
              (.local s100 1 (.manyPtr true Ty.u8))
              (.intLit s100 Ty.usize 0)
              (.local s100 3 Ty.usize) ])) =
      .ev (.fault fault) := by
    have hrun := runTask_expr_memcpy p o 27
      stEntry stEntry stEntry s100
      (.subslice s100 (.slice false Ty.u8)
        (.local s100 0 (.manyPtr false Ty.u8))
        (.local s100 2 Ty.usize)
        (.binop s100 Ty.usize .add
          (.local s100 2 Ty.usize) (.local s100 3 Ty.usize)))
      (.subslice s100 (.slice true Ty.u8)
        (.local s100 1 (.manyPtr true Ty.u8))
        (.intLit s100 Ty.usize 0)
        (.local s100 3 Ty.usize))
      dd ds Ty.u8 Ty.u8 hDstEval hSrcEval rfl
    simpa [hm'] using hrun
  have hStmtFault : runTask p o 29
      (.stmt stEntry fusedMemcpyStmt) = .ex (.faulted fault) := by
    have h := sc_stmt_exprStmt_faulted p o 29 (by omega) stEntry
      (.builtin s100 Ty.unit .memcpy
        [ .subslice s100 (.slice false Ty.u8)
            (.local s100 0 (.manyPtr false Ty.u8))
            (.local s100 2 Ty.usize)
            (.binop s100 Ty.usize .add
              (.local s100 2 Ty.usize) (.local s100 3 Ty.usize)),
          .subslice s100 (.slice true Ty.u8)
            (.local s100 1 (.manyPtr true Ty.u8))
            (.intLit s100 Ty.usize 0)
            (.local s100 3 Ty.usize) ])
      fault hExprEval
    simpa [fusedMemcpyStmt, fusedMemcpyDstRange, fusedMemcpySrcRange, scSpan]
      using h
  have hBodySeq : runTask p o 30 (.stmt stEntry fn.body) =
      .ex (.faulted fault) := by
    have h := sc_stmt_seq_faulted p o 30 (by omega) stEntry
      fusedMemcpyStmt (.ret s100 (.unitLit s100)) fault hStmtFault
    simpa [fn, fusedMemcpyFunc, scSpan] using h
  have hBlock : runTask p o 31
      (.stmt stEntry (Stmt.block fn.span fn.body)) =
      .ex (.faulted fault) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } fn.body) =
        .ex (.faulted fault) := by
      simpa [stEntry] using hBodySeq
    exact sc_stmt_block_faulted p o 31 (by omega) stEntry fn.span fn.body
      fault hb
  have hfunc : p.func? 0 = some fn := by
    simp [p, fusedMemcpyProgram, fn, fusedMemcpyFunc, Program.func?]
  have hlen : ([rawVal, docVal, beforeVal, lenVal] : List Val).length =
      fn.params.length := by
    simp [fn, fusedMemcpyFunc]
  have hcall := sc_call_faulted p o 32 (by omega) 0
    [rawVal, docVal, beforeVal, lenVal] st0 fn fault hfunc hlen
    (by simpa [stEntry] using hBlock)
  have hres : call p o 32 0 [rawVal, docVal, beforeVal, lenVal] st0 =
      .fault fault := by
    change (runTask p o 32
      (.call 0 [rawVal, docVal, beforeVal, lenVal] st0)).asRun =
      .fault fault
    rw [hcall]
    rfl
  simpa [p, o, rawVal, docVal, beforeVal, lenVal, st0] using hres

private theorem dumpsMemset_program_memset_fault
    (self : PtrDesc) (h : Heap) (sd : Slice) (fault : SemFault)
    (hfield : evalFieldSlice dumpsMemsetProgram self guardClosureTy "heads"
      (.slice false Ty.u16) 0 none = .ok (.slice sd Ty.u16))
    (hm : liftAccessExcept
      (SliceOps.memset? sd Ty.u16 h (.scalar (.int false 16 65535))) =
      .error fault) :
    call dumpsMemsetProgram ExternOracle.never 32 0
      [.singlePtr self guardClosureTy]
      { initialState with heap := h } = .fault fault := by
  let p : Program := dumpsMemsetProgram
  let o : ExternOracle := ExternOracle.never
  let fn : Func := dumpsMemsetFunc
  let selfVal : Val := .singlePtr self guardClosureTy
  let noIndexVal : Val := .scalar (.int false 16 65535)
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with env := Env.ofParams fn.params [selfVal], defers := [] }
  have henvSelf : Env.lookup stEntry.env 0 =
      some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, st0, fn, dumpsMemsetFunc, selfVal, Env.ofParams,
      Env.lookup]
  have hfield' : evalFieldSlice p self guardClosureTy "heads"
      (.slice false Ty.u16) 0 none = .ok (.slice sd Ty.u16) := by
    simpa [p] using hfield
  have heSelf : runTask p o 26
      (.expr stEntry (.local s100 0 (.ptr false guardClosureTy))) =
      .ev (.ok (.singlePtr self guardClosureTy) stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 0 (.ptr false guardClosureTy)
      ⟨0, selfVal, .const⟩ henvSelf
  have hloSlice : runTask p o 26
      (.expr stEntry (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stEntry) :=
    sc_expr_intLit p o 26 (by omega) stEntry Ty.usize 0
      (.scalar (.int false 64 0))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize])
  have hfieldRun := runTask_expr_fieldSlice_open p o 26
    stEntry stEntry stEntry s100 (.slice false Ty.u16)
    (.local s100 0 (.ptr false guardClosureTy))
    (.intLit s100 Ty.usize 0) "heads" self guardClosureTy
    (.scalar (.int false 64 0)) 0 heSelf hloSlice rfl
  have hSliceEval : runTask p o 27
      (.expr stEntry dumpsMemsetSliceExpr) =
      .ev (.ok (.slice sd Ty.u16) stEntry) := by
    rw [hfield'] at hfieldRun
    simpa [dumpsMemsetSliceExpr] using hfieldRun
  have hfindGlobal : p.globals.find? (fun d => d.name == "no_index") =
      some noIndexGlobal := by
    simp [p, dumpsMemsetProgram, noIndexGlobal]
  have hvalGlobal : Val.ofIntAt? noIndexGlobal.ty noIndexGlobal.value =
      some noIndexVal := by
    rw [guardNoIndexGlobal_checked.2.1, guardNoIndexGlobal_checked.1]
    simp [noIndexVal, Val.ofIntAt?, SVal.ofIntAt?, Ty.u16]
  have hConstEval : runTask p o 27
      (.expr stEntry (.comptimeConst s100 Ty.u16 "no_index")) =
      .ev (.ok noIndexVal stEntry) :=
    sc_expr_comptimeConst p o 27 (by omega) stEntry Ty.u16 "no_index"
      noIndexGlobal noIndexVal hfindGlobal guardNoIndexGlobal_checked.2.1
      hvalGlobal
  have hm' : liftAccessExcept
      (SliceOps.memset? sd Ty.u16 stEntry.heap noIndexVal) =
      .error fault := by
    simpa [stEntry, st0] using hm
  have hExprEval : runTask p o 28
      (.expr stEntry
        (.builtin s100 Ty.unit .memset
          [dumpsMemsetSliceExpr,
           .comptimeConst s100 Ty.u16 "no_index"])) =
      .ev (.fault fault) := by
    have hrun := runTask_expr_memset p o 27
      stEntry stEntry stEntry s100 dumpsMemsetSliceExpr
      (.comptimeConst s100 Ty.u16 "no_index") sd Ty.u16 noIndexVal
      hSliceEval hConstEval
    simpa [hm'] using hrun
  have hStmtFault : runTask p o 29
      (.stmt stEntry dumpsMemsetStmt) = .ex (.faulted fault) := by
    have h := sc_stmt_exprStmt_faulted p o 29 (by omega) stEntry
      (.builtin s100 Ty.unit .memset
        [dumpsMemsetSliceExpr,
         .comptimeConst s100 Ty.u16 "no_index"])
      fault hExprEval
    simpa [dumpsMemsetStmt, dumpsMemsetSliceExpr, scSpan] using h
  have hBodySeq : runTask p o 30 (.stmt stEntry fn.body) =
      .ex (.faulted fault) := by
    have h := sc_stmt_seq_faulted p o 30 (by omega) stEntry
      dumpsMemsetStmt (.ret s100 (.unitLit s100)) fault hStmtFault
    simpa [fn, dumpsMemsetFunc, scSpan] using h
  have hBlock : runTask p o 31
      (.stmt stEntry (Stmt.block fn.span fn.body)) =
      .ex (.faulted fault) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } fn.body) =
        .ex (.faulted fault) := by
      simpa [stEntry] using hBodySeq
    exact sc_stmt_block_faulted p o 31 (by omega) stEntry fn.span fn.body
      fault hb
  have hfunc : p.func? 0 = some fn := by
    simp [p, dumpsMemsetProgram, fn, dumpsMemsetFunc, Program.func?]
  have hlen : ([selfVal] : List Val).length = fn.params.length := by
    simp [fn, dumpsMemsetFunc]
  have hcall := sc_call_faulted p o 32 (by omega) 0
    [selfVal] st0 fn fault hfunc hlen
    (by simpa [stEntry] using hBlock)
  have hres : call p o 32 0 [selfVal] st0 = .fault fault := by
    change (runTask p o 32 (.call 0 [selfVal] st0)).asRun =
      .fault fault
    rw [hcall]
    rfl
  simpa [p, o, selfVal, st0] using hres

private theorem dumpsMemset_program_fieldSlice_fault
    (self : PtrDesc) (h : Heap) (fault : SemFault)
    (hfield : evalFieldSlice dumpsMemsetProgram self guardClosureTy "heads"
      (.slice false Ty.u16) 0 none = .error fault) :
    call dumpsMemsetProgram ExternOracle.never 32 0
      [.singlePtr self guardClosureTy]
      { initialState with heap := h } = .fault fault := by
  let p : Program := dumpsMemsetProgram
  let o : ExternOracle := ExternOracle.never
  let fn : Func := dumpsMemsetFunc
  let selfVal : Val := .singlePtr self guardClosureTy
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with env := Env.ofParams fn.params [selfVal], defers := [] }
  have henvSelf : Env.lookup stEntry.env 0 =
      some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, st0, fn, dumpsMemsetFunc, selfVal, Env.ofParams,
      Env.lookup]
  have hfield' : evalFieldSlice p self guardClosureTy "heads"
      (.slice false Ty.u16) 0 none = .error fault := by
    simpa [p] using hfield
  have heSelf : runTask p o 26
      (.expr stEntry (.local s100 0 (.ptr false guardClosureTy))) =
      .ev (.ok (.singlePtr self guardClosureTy) stEntry) :=
    sc_expr_local p o 26 (by omega) stEntry 0 (.ptr false guardClosureTy)
      ⟨0, selfVal, .const⟩ henvSelf
  have hloSlice : runTask p o 26
      (.expr stEntry (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stEntry) :=
    sc_expr_intLit p o 26 (by omega) stEntry Ty.usize 0
      (.scalar (.int false 64 0))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize])
  have hfieldRun := runTask_expr_fieldSlice_open p o 26
    stEntry stEntry stEntry s100 (.slice false Ty.u16)
    (.local s100 0 (.ptr false guardClosureTy))
    (.intLit s100 Ty.usize 0) "heads" self guardClosureTy
    (.scalar (.int false 64 0)) 0 heSelf hloSlice rfl
  have hSliceFault : runTask p o 27
      (.expr stEntry dumpsMemsetSliceExpr) = .ev (.fault fault) := by
    rw [hfield'] at hfieldRun
    simpa [dumpsMemsetSliceExpr] using hfieldRun
  have hExprFault : runTask p o 28
      (.expr stEntry
        (.builtin s100 Ty.unit .memset
          [dumpsMemsetSliceExpr,
           .comptimeConst s100 Ty.u16 "no_index"])) =
      .ev (.fault fault) :=
    runTask_expr_memset_arg_fault p o 27 stEntry s100
      dumpsMemsetSliceExpr (.comptimeConst s100 Ty.u16 "no_index")
      fault hSliceFault
  have hStmtFault : runTask p o 29
      (.stmt stEntry dumpsMemsetStmt) = .ex (.faulted fault) := by
    have h := sc_stmt_exprStmt_faulted p o 29 (by omega) stEntry
      (.builtin s100 Ty.unit .memset
        [dumpsMemsetSliceExpr,
         .comptimeConst s100 Ty.u16 "no_index"])
      fault hExprFault
    simpa [dumpsMemsetStmt, dumpsMemsetSliceExpr, scSpan] using h
  have hBodySeq : runTask p o 30 (.stmt stEntry fn.body) =
      .ex (.faulted fault) := by
    have h := sc_stmt_seq_faulted p o 30 (by omega) stEntry
      dumpsMemsetStmt (.ret s100 (.unitLit s100)) fault hStmtFault
    simpa [fn, dumpsMemsetFunc, scSpan] using h
  have hBlock : runTask p o 31
      (.stmt stEntry (Stmt.block fn.span fn.body)) =
      .ex (.faulted fault) := by
    have hb : runTask p o 30
        (.stmt { stEntry with defers := [] } fn.body) =
        .ex (.faulted fault) := by
      simpa [stEntry] using hBodySeq
    exact sc_stmt_block_faulted p o 31 (by omega) stEntry fn.span fn.body
      fault hb
  have hfunc : p.func? 0 = some fn := by
    simp [p, dumpsMemsetProgram, fn, dumpsMemsetFunc, Program.func?]
  have hlen : ([selfVal] : List Val).length = fn.params.length := by
    simp [fn, dumpsMemsetFunc]
  have hcall := sc_call_faulted p o 32 (by omega) 0
    [selfVal] st0 fn fault hfunc hlen
    (by simpa [stEntry] using hBlock)
  have hres : call p o 32 0 [selfVal] st0 = .fault fault := by
    change (runTask p o 32 (.call 0 [selfVal] st0)).asRun =
      .fault fault
    rw [hcall]
    rfl
  simpa [p, o, selfVal, st0] using hres

/-! ## C11: concrete non-vacuity witnesses -/

private def ebZeroAlloc : Alloc :=
  { extent := 4,
    bytes := fun i => if i < 4 then (0xAA : UInt8) else 0,
    init := fun _ => false }

private def ebZeroHeap : Heap := Heap.empty.setAlloc 0 ebZeroAlloc

private def ebShortAlloc : Alloc :=
  { extent := 2, bytes := fun _ => (0xAA : UInt8), init := fun _ => true }

private def ebShortHeap : Heap := Heap.empty.setAlloc 0 ebShortAlloc

private def ebRawWritable : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := true }

private def ebRawReadOnly : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

private def ebDocReadOnly : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u8, isConst := true, many := true }

private def ebCopyDstAlloc : Alloc :=
  { extent := 6,
    bytes := fun i => if i < 6 then (0xAA : UInt8) else 0,
    init := fun _ => false }

private def ebCopySrcAlloc : Alloc :=
  { extent := 3,
    bytes := fun i =>
      if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 0,
    init := fun i => decide (i < 3) }

private def ebCopyHeap : Heap :=
  (Heap.empty.setAlloc 0 ebCopyDstAlloc).setAlloc 1 ebCopySrcAlloc

private def ebOverlapAlloc : Alloc :=
  { extent := 8, bytes := fun _ => 0, init := fun _ => true }

private def ebOverlapHeap : Heap := Heap.empty.setAlloc 0 ebOverlapAlloc

private def ebUninitDstAlloc : Alloc :=
  { extent := 4, bytes := fun _ => (0xAA : UInt8), init := fun _ => true }

private def ebUninitSrcAlloc : Alloc :=
  { extent := 3,
    bytes := fun i =>
      if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 3 else 0,
    init := fun _ => false }

private def ebUninitHeap : Heap :=
  (Heap.empty.setAlloc 0 ebUninitDstAlloc).setAlloc 1 ebUninitSrcAlloc

private def ebGuardAlloc : Alloc :=
  { extent := 12552,
    bytes := fun i => if i < 12552 then (0xAA : UInt8) else 0,
    init := fun _ => false }

private def ebGuardHeap : Heap := Heap.empty.setAlloc 0 ebGuardAlloc

private def ebGuardShortAlloc : Alloc :=
  { extent := 100, bytes := fun _ => (0xAA : UInt8), init := fun _ => true }

private def ebGuardShortHeap : Heap := Heap.empty.setAlloc 0 ebGuardShortAlloc

private def ebGuardSelf : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

private def ebGuardSelfConst : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := false }

theorem witness_fusedMemset_zero :
    ∃ st' : State,
      call fusedMemsetProgram ExternOracle.never 32 0
        [.manyPtr ebRawWritable Ty.u8, .scalar (.int false 64 3)]
        { initialState with heap := ebZeroHeap } =
        .ok (.scalar .unit) st' ∧
      st'.heap.byte? 0 0 = some 0 ∧
      st'.heap.byte? 0 1 = some 0 ∧
      st'.heap.byte? 0 2 = some 0 ∧
      st'.heap.byte? 0 3 = some 0xAA ∧
      Heap.initialized st'.heap 0 0 = true ∧
      Heap.initialized st'.heap 0 1 = true ∧
      Heap.initialized st'.heap 0 2 = true ∧
      Heap.initialized st'.heap 0 3 = false := by
  obtain ⟨st', hrun, hframe, hinit, hbytes⟩ :=
    fusedMemset_program_denotation ebRawWritable 3 ebZeroHeap ebZeroAlloc
      rfl rfl
      (by simp [ebRawWritable, ebZeroHeap, ebZeroAlloc, Heap.lookup,
        Heap.setAlloc, Heap.empty])
      (by decide) (by decide) (by decide)
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ebRawWritable] using hbytes 0 (by decide)
  · simpa [ebRawWritable] using hbytes 1 (by decide)
  · simpa [ebRawWritable] using hbytes 2 (by decide)
  · have h := hframe.1 0 3 (by decide)
    simpa [ebRawWritable, ebZeroHeap, ebZeroAlloc, Heap.byte?, Heap.lookup,
      Heap.setAlloc, Heap.empty, Alloc.inBounds] using h
  · simpa [ebRawWritable] using hinit 0 (by decide)
  · simpa [ebRawWritable] using hinit 1 (by decide)
  · simpa [ebRawWritable] using hinit 2 (by decide)
  · have h := hframe.2 0 3 (by decide)
    simpa [ebRawWritable, ebZeroHeap, ebZeroAlloc, Heap.initialized,
      Alloc.readable, Alloc.inBounds, Heap.lookup, Heap.setAlloc,
      Heap.empty] using h

theorem witness_fusedMemset_readOnly :
    call fusedMemsetProgram ExternOracle.never 32 0
      [.manyPtr ebRawReadOnly Ty.u8, .scalar (.int false 64 3)]
      { initialState with heap := ebZeroHeap } =
      .fault (.mem .readOnlyWrite) := by
  let s : Slice := ⟨0, 0, 3, .readOnly⟩
  have hsub : PtrOps.subslice? ebRawReadOnly Ty.u8 0 3 = .ok s :=
    ptrSubslice_u8_zero_readOnly ebRawReadOnly 3 rfl rfl (by decide)
  have hb : s.boundsFault? ebZeroHeap = none := by
    unfold Slice.boundsFault?
    simp [s, Slice.stop, ebZeroHeap, ebZeroAlloc, Heap.lookup,
      Heap.setAlloc, Heap.empty]
  have hro : s.writable = false := by simp [Slice.writable, s]
  have hm0 := SliceOps.memset?_readOnly_fault (s := s) (elem := Ty.u8)
    (h := ebZeroHeap) (v := .scalar (.int false 8 0)) hb hro
  have hm : liftAccessExcept
      (SliceOps.memset? s Ty.u8 ebZeroHeap (.scalar (.int false 8 0))) =
      .error (.mem .readOnlyWrite) := by
    rw [hm0]
    rfl
  exact fusedMemset_program_fault ebRawReadOnly 3 ebZeroHeap s
    (.mem .readOnlyWrite) rfl hsub (by decide) hm

theorem witness_fusedMemset_outOfBounds :
    call fusedMemsetProgram ExternOracle.never 32 0
      [.manyPtr ebRawWritable Ty.u8, .scalar (.int false 64 3)]
      { initialState with heap := ebShortHeap } =
      .fault (.mem .outOfBounds) := by
  let s : Slice := ⟨0, 0, 3, .writable⟩
  have hsub : PtrOps.subslice? ebRawWritable Ty.u8 0 3 = .ok s :=
    ptrSubslice_u8_zero_writable ebRawWritable 3 rfl rfl (by decide)
  have hbf : s.boundsFault? ebShortHeap = some .outOfBounds := by
    unfold Slice.boundsFault?
    simp [s, Slice.stop, ebShortHeap, ebShortAlloc, Heap.lookup,
      Heap.setAlloc, Heap.empty]
  have hm0 := SliceOps.memset?_bounds_fault (s := s) (elem := Ty.u8)
    (h := ebShortHeap) (v := .scalar (.int false 8 0)) hbf
  have hm : liftAccessExcept
      (SliceOps.memset? s Ty.u8 ebShortHeap (.scalar (.int false 8 0))) =
      .error (.mem .outOfBounds) := by
    rw [hm0]
    rfl
  exact fusedMemset_program_fault ebRawWritable 3 ebShortHeap s
    (.mem .outOfBounds) rfl hsub (by decide) hm

theorem witness_fusedMemcpy_copy :
    ∃ st' : State,
      call fusedMemcpyProgram ExternOracle.never 32 0
        [.manyPtr ebRawWritable Ty.u8, .manyPtr ebDocReadOnly Ty.u8,
         .scalar (.int false 64 1), .scalar (.int false 64 3)]
        { initialState with heap := ebCopyHeap } =
        .ok (.scalar .unit) st' ∧
      st'.heap.byte? 0 1 = some 1 ∧
      st'.heap.byte? 0 2 = some 2 ∧
      st'.heap.byte? 0 3 = some 3 ∧
      Heap.initialized st'.heap 0 1 = true ∧
      Heap.initialized st'.heap 0 2 = true ∧
      Heap.initialized st'.heap 0 3 = true ∧
      st'.heap.byte? 0 0 = some 0xAA ∧
      st'.heap.byte? 0 4 = some 0xAA := by
  obtain ⟨st', hrun, hframe, hinit, hbytes⟩ :=
    fusedMemcpy_program_denotation ebRawWritable ebDocReadOnly 1 3
      ebCopyHeap ebCopyDstAlloc ebCopySrcAlloc
      rfl rfl rfl rfl
      (by simp [ebRawWritable, ebCopyHeap, ebCopyDstAlloc, ebCopySrcAlloc,
        Heap.lookup, Heap.setAlloc, Heap.empty])
      (by simp [ebDocReadOnly, ebCopyHeap, ebCopyDstAlloc, ebCopySrcAlloc,
        Heap.lookup, Heap.setAlloc, Heap.empty])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
      (by
        intro k hk
        unfold Slice.readableAt Slice.readFault? Slice.boundsFault?
        simp [Slice.stop, ebDocReadOnly, ebCopyHeap, ebCopyDstAlloc,
          ebCopySrcAlloc, Heap.lookup, Heap.setAlloc, Heap.empty, hk])
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := hbytes 0 (by decide)
    simpa [ebRawWritable, ebDocReadOnly, ebCopyHeap, ebCopyDstAlloc,
      ebCopySrcAlloc, Heap.byte?, Heap.lookup, Heap.setAlloc,
      Heap.empty, Alloc.inBounds] using hb
  · have hb := hbytes 1 (by decide)
    simpa [ebRawWritable, ebDocReadOnly, ebCopyHeap, ebCopyDstAlloc,
      ebCopySrcAlloc, Heap.byte?, Heap.lookup, Heap.setAlloc,
      Heap.empty, Alloc.inBounds] using hb
  · have hb := hbytes 2 (by decide)
    simpa [ebRawWritable, ebDocReadOnly, ebCopyHeap, ebCopyDstAlloc,
      ebCopySrcAlloc, Heap.byte?, Heap.lookup, Heap.setAlloc,
      Heap.empty, Alloc.inBounds] using hb
  · simpa [ebRawWritable] using hinit 0 (by decide)
  · simpa [ebRawWritable] using hinit 1 (by decide)
  · simpa [ebRawWritable] using hinit 2 (by decide)
  · have h := hframe.1 0 0 (by decide)
    simpa [ebRawWritable, ebCopyHeap, ebCopyDstAlloc, ebCopySrcAlloc,
      Heap.byte?, Heap.lookup, Heap.setAlloc, Heap.empty,
      Alloc.inBounds] using h
  · have h := hframe.1 0 4 (by decide)
    simpa [ebRawWritable, ebCopyHeap, ebCopyDstAlloc, ebCopySrcAlloc,
      Heap.byte?, Heap.lookup, Heap.setAlloc, Heap.empty,
      Alloc.inBounds] using h

theorem witness_fusedMemcpy_overlap :
    call fusedMemcpyProgram ExternOracle.never 32 0
      [.manyPtr ebRawWritable Ty.u8,
       .manyPtr { alloc := 0, offset := 2, elem := .u8,
                  isConst := true, many := true } Ty.u8,
       .scalar (.int false 64 0), .scalar (.int false 64 4)]
      { initialState with heap := ebOverlapHeap } =
      .fault .overlap := by
  let docDesc : PtrDesc :=
    { alloc := 0, offset := 2, elem := .u8, isConst := true, many := true }
  let dd : Slice := ⟨0, 0, 4, .writable⟩
  let ds : Slice := ⟨0, 2, 4, .readOnly⟩
  have hlook : ebOverlapHeap.lookup 0 = some ebOverlapAlloc := by
    simp [ebOverlapHeap, ebOverlapAlloc, Heap.lookup, Heap.setAlloc,
      Heap.empty]
  have hbd : dd.boundsFault? ebOverlapHeap = none :=
    boundsFault?_none_of_lookup (s := dd) (a := ebOverlapAlloc) hlook
      (by simp [dd, ebOverlapAlloc])
  have hbs : ds.boundsFault? ebOverlapHeap = none :=
    boundsFault?_none_of_lookup (s := ds) (a := ebOverlapAlloc) hlook
      (by simp [ds, ebOverlapAlloc])
  have hwd : dd.writable = true := by simp [Slice.writable, dd]
  have hov : Slice.disjoint dd ds = false := by
    simp [Slice.disjoint, Slice.aliases, Slice.overlaps, Slice.stop, dd, ds]
  have hm0 := SliceOps.memcpy?_overlap (dst := dd) (src := ds)
    (elem := Ty.u8) (h := ebOverlapHeap) hbd hbs hwd rfl hov
  have hm : liftAccessExcept
      (SliceOps.memcpy? dd ds Ty.u8 ebOverlapHeap) =
      .error .overlap := by
    rw [hm0]
    rfl
  have hsubD : PtrOps.subslice? ebRawWritable Ty.u8 0 (0 + 4) =
      .ok dd :=
    ptrSubslice_u8_from_writable ebRawWritable 0 4 rfl rfl (by decide)
  have hsubS : PtrOps.subslice? docDesc Ty.u8 0 4 = .ok ds :=
    ptrSubslice_u8_zero_readOnly docDesc 4 (by simp [docDesc])
      (by simp [docDesc]) (by decide)
  exact fusedMemcpy_program_fault ebRawWritable docDesc 0 4 ebOverlapHeap
    dd ds .overlap hsubD hsubS (by decide) hm

theorem witness_fusedMemcpy_uninitialized :
    call fusedMemcpyProgram ExternOracle.never 32 0
      [.manyPtr ebRawWritable Ty.u8, .manyPtr ebDocReadOnly Ty.u8,
       .scalar (.int false 64 0), .scalar (.int false 64 3)]
      { initialState with heap := ebUninitHeap } =
      .fault (.mem .uninitializedRead) := by
  let dd : Slice := ⟨0, 0, 3, .writable⟩
  let ds : Slice := ⟨1, 0, 3, .readOnly⟩
  have hlook0 : ebUninitHeap.lookup 0 = some ebUninitDstAlloc := by
    simp [ebUninitHeap, ebUninitDstAlloc, ebUninitSrcAlloc, Heap.lookup,
      Heap.setAlloc, Heap.empty]
  have hlook1 : ebUninitHeap.lookup 1 = some ebUninitSrcAlloc := by
    simp [ebUninitHeap, ebUninitDstAlloc, ebUninitSrcAlloc, Heap.lookup,
      Heap.setAlloc, Heap.empty]
  have hbd : dd.boundsFault? ebUninitHeap = none :=
    boundsFault?_none_of_lookup (s := dd) (a := ebUninitDstAlloc) hlook0
      (by simp [dd, ebUninitDstAlloc])
  have hbs : ds.boundsFault? ebUninitHeap = none :=
    boundsFault?_none_of_lookup (s := ds) (a := ebUninitSrcAlloc) hlook1
      (by simp [ds, ebUninitSrcAlloc])
  have hwd : dd.writable = true := by simp [Slice.writable, dd]
  have hdisj : Slice.disjoint dd ds = true := by
    simp [Slice.disjoint, Slice.aliases, Slice.overlaps, dd, ds]
  have hbad : ∃ k, k < ds.length ∧
      Slice.readableAt ds ebUninitHeap k = false := by
    refine ⟨0, by simp [ds], ?_⟩
    unfold Slice.readableAt Slice.readFault? Slice.boundsFault?
    simp [Slice.stop, ds, ebUninitHeap, ebUninitDstAlloc, ebUninitSrcAlloc,
      Heap.lookup, Heap.setAlloc, Heap.empty]
  obtain ⟨k, hk, hmem0⟩ := SliceOps.memcpy?_uninitialized_fault
    (dst := dd) (src := ds) (elem := Ty.u8) (h := ebUninitHeap)
    (sz := 1) hbd hbs hwd rfl hdisj rfl (by decide) (by simp [dd]) hbad
  have hm : liftAccessExcept
      (SliceOps.memcpy? dd ds Ty.u8 ebUninitHeap) =
      .error (.mem .uninitializedRead) := by
    rw [hmem0]
    rfl
  have hsubD : PtrOps.subslice? ebRawWritable Ty.u8 0 (0 + 3) =
      .ok dd :=
    ptrSubslice_u8_from_writable ebRawWritable 0 3 rfl rfl (by decide)
  have hsubS : PtrOps.subslice? ebDocReadOnly Ty.u8 0 3 = .ok ds :=
    ptrSubslice_u8_zero_readOnly ebDocReadOnly 3 rfl rfl (by decide)
  exact fusedMemcpy_program_fault ebRawWritable ebDocReadOnly 0 3
    ebUninitHeap dd ds (.mem .uninitializedRead) hsubD hsubS
    (by decide) hm

theorem witness_dumpsMemset_heads :
    ∃ st' : State,
      call dumpsMemsetProgram ExternOracle.never 32 0
        [.singlePtr ebGuardSelf guardClosureTy]
        { initialState with heap := ebGuardHeap } =
        .ok (.scalar .unit) st' ∧
      (∀ k, k < 256 →
        st'.heap.byte? 0 (12288 + k) = some (0xFF : UInt8)) ∧
      (∀ i, i < guardHeadsElems →
        st'.heap.byte? 0 (guardHeadsOffset + 2 * i) =
            some (0xFF : UInt8) ∧
        st'.heap.byte? 0 (guardHeadsOffset + 2 * i + 1) =
            some (0xFF : UInt8)) ∧
      (∀ k, k < 256 →
        Heap.initialized st'.heap 0 (12288 + k) = true) ∧
      st'.heap.byte? 0 0 = some 0xAA ∧
      st'.heap.byte? 0 12544 = some 0xAA := by
  obtain ⟨st', hrun, hframe, hinit, hbytes, hpair⟩ :=
    dumpsMemset_program_denotation ebGuardSelf ebGuardHeap ebGuardAlloc
      rfl
      (by simp [ebGuardSelf, ebGuardHeap, ebGuardAlloc, Heap.lookup,
        Heap.setAlloc, Heap.empty])
      (by decide) (by decide)
  refine ⟨st', hrun, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simpa [ebGuardSelf] using hbytes k hk
  · intro i hi
    simpa [ebGuardSelf] using hpair i hi
  · intro k hk
    simpa [ebGuardSelf] using hinit k hk
  · have h := hframe.1 0 0 (by decide)
    simpa [ebGuardSelf, ebGuardHeap, ebGuardAlloc, Heap.byte?,
      Heap.lookup, Heap.setAlloc, Heap.empty, Alloc.inBounds] using h
  · have h := hframe.1 0 12544 (by decide)
    simpa [ebGuardSelf, ebGuardHeap, ebGuardAlloc, Heap.byte?,
      Heap.lookup, Heap.setAlloc, Heap.empty, Alloc.inBounds] using h

theorem witness_dumpsMemset_outOfBounds :
    call dumpsMemsetProgram ExternOracle.never 32 0
      [.singlePtr ebGuardSelf guardClosureTy]
      { initialState with heap := ebGuardShortHeap } =
      .fault (.mem .outOfBounds) := by
  let sd : Slice := ⟨0, 12288, 256, .writable⟩
  have hlay : dumpsMemsetProgram.layout.lookup "Guard" =
      some guardClosureLayout := by
    simp [dumpsMemsetProgram, LayoutTable.lookup, lookupPair?]
  have hfield : evalFieldSlice dumpsMemsetProgram ebGuardSelf
      guardClosureTy "heads" (.slice false Ty.u16) 0 none =
      .ok (.slice sd Ty.u16) := by
    have h := evalFieldSlice_guard_heads dumpsMemsetProgram ebGuardSelf
      hlay rfl (by decide)
    simpa [ebGuardSelf, sd] using h
  have hbf : sd.boundsFault? ebGuardShortHeap = some .outOfBounds := by
    unfold Slice.boundsFault?
    simp [sd, Slice.stop, ebGuardShortHeap, ebGuardShortAlloc,
      Heap.lookup, Heap.setAlloc, Heap.empty]
  have hm0 := SliceOps.memset?_bounds_fault (s := sd) (elem := Ty.u16)
    (h := ebGuardShortHeap) (v := .scalar (.int false 16 65535)) hbf
  have hm : liftAccessExcept
      (SliceOps.memset? sd Ty.u16 ebGuardShortHeap
        (.scalar (.int false 16 65535))) =
      .error (.mem .outOfBounds) := by
    rw [hm0]
    rfl
  exact dumpsMemset_program_memset_fault ebGuardSelf ebGuardShortHeap sd
    (.mem .outOfBounds) hfield hm

theorem witness_dumpsMemset_readOnly_const :
    call dumpsMemsetProgram ExternOracle.never 32 0
      [.singlePtr ebGuardSelfConst guardClosureTy]
      { initialState with heap := ebGuardHeap } =
      .fault .unsupportedLayout := by
  have hlay : dumpsMemsetProgram.layout.lookup "Guard" =
      some guardClosureLayout := by
    simp [dumpsMemsetProgram, LayoutTable.lookup, lookupPair?]
  have hneq : ((.slice false Ty.u16 : Ty) ==
      Ty.slice true Ty.u16) = false := by
    change Ty.eq (Ty.slice false Ty.u16) (Ty.slice true Ty.u16) = false
    simp [Ty.eq, tyEqD]
  have hfield : evalFieldSlice dumpsMemsetProgram ebGuardSelfConst
      guardClosureTy "heads" (.slice false Ty.u16) 0 none =
      .error .unsupportedLayout := by
    unfold evalFieldSlice
    simp [guardClosureTy, guardClosureLayout, hlay, lookupPair?,
      Ty.byteSize?, ebGuardSelfConst, hneq]
  exact dumpsMemset_program_fieldSlice_fault ebGuardSelfConst ebGuardHeap
    .unsupportedLayout hfield

/-! ## C4 malformed `fieldSlice` and `sliceToEnd` well-formedness negatives -/

private def c4GuardTy : Ty :=
  .strct "G" false
    [("heads", .array 128 Ty.u16), ("other", Ty.u16)]

private def c4ValidLayout : LayoutTable :=
  [("G", ⟨258, [("heads", 0), ("other", 256)]⟩)]

private def c4Program (layout : LayoutTable) : Program :=
  { funcs := [], externs := [], asserts := [], entry := 0,
    layout := layout, globals := [], tables := [] }

private def c4Ctx : LocalCtx := [(0, .ptr false c4GuardTy, .const)]

private def c4BaseExpr : Zjson.Theory.ZigSubset.Expr :=
  .local s100 0 (.ptr false c4GuardTy)

private def c4EmptyCtx : LocalCtx := []

private def c4NonPtrBaseExpr : Zjson.Theory.ZigSubset.Expr :=
  .intLit s100 Ty.usize 0

private def c4NonStructPtrCtx : LocalCtx := [(0, .ptr false Ty.u16, .const)]

private def c4NonStructPtrBaseExpr : Zjson.Theory.ZigSubset.Expr :=
  .local s100 0 (.ptr false Ty.u16)

private def c4ArrayCtx : LocalCtx := [(0, .array 2 Ty.u8, .const)]

private def c4ArrayBaseExpr : Zjson.Theory.ZigSubset.Expr :=
  .local s100 0 (.array 2 Ty.u8)

private def c4FieldSliceExpr (field : String) (resTy : Ty)
    (base : Zjson.Theory.ZigSubset.Expr) : Zjson.Theory.ZigSubset.Expr :=
  .builtin s100 resTy (.fieldSlice field)
    [base, .intLit s100 Ty.usize 0]

private def c4SliceCtx : LocalCtx := [(0, .slice false Ty.u8, .const)]

private def c4SliceBaseExpr : Zjson.Theory.ZigSubset.Expr :=
  .local s100 0 (.slice false Ty.u8)

private def c4BoundExpr : Zjson.Theory.ZigSubset.Expr :=
  .intLit s100 Ty.usize 0

#guard Expr.wf (c4Program c4ValidLayout) Ty.unit c4Ctx 2
  (c4FieldSliceExpr "heads" (.slice false Ty.u16) c4BaseExpr) = true

#guard Expr.wf (c4Program c4ValidLayout) Ty.unit c4SliceCtx 2
  (.builtin s100 (.slice false Ty.u8) .sliceToEnd
    [c4SliceBaseExpr, c4BoundExpr]) = true

#guard Expr.wf (c4Program []) Ty.unit c4Ctx 2
  (c4FieldSliceExpr "heads" (.slice false Ty.u16) c4BaseExpr) = false

#guard Expr.wf (c4Program c4ValidLayout) Ty.unit c4Ctx 2
  (c4FieldSliceExpr "other" (.slice false Ty.u16) c4BaseExpr) = false

#guard Expr.wf (c4Program [("G", ⟨255, [("heads", 0)]⟩)])
  Ty.unit c4Ctx 2
  (c4FieldSliceExpr "heads" (.slice false Ty.u16) c4BaseExpr) = false

#guard Expr.wf (c4Program c4ValidLayout) Ty.unit c4EmptyCtx 2
  (c4FieldSliceExpr "heads" (.slice false Ty.u16) c4NonPtrBaseExpr) = false

#guard Expr.wf (c4Program c4ValidLayout) Ty.unit c4NonStructPtrCtx 2
  (c4FieldSliceExpr "nope" (.slice false Ty.u16)
    c4NonStructPtrBaseExpr) = false

#guard Expr.wf (c4Program c4ValidLayout) Ty.unit c4ArrayCtx 2
  (.subslice s100 (.slice false Ty.u8) c4ArrayBaseExpr
    c4BoundExpr c4BoundExpr) = false

#guard Expr.wf (c4Program c4ValidLayout) Ty.unit c4Ctx 2
  (.builtin s100 (.slice false Ty.u8) .sliceToEnd
    [c4BaseExpr, c4BoundExpr]) = false

#guard Expr.wf (c4Program c4ValidLayout) Ty.unit c4SliceCtx 2
  (.builtin s100 (.slice false Ty.u8) .sliceToEnd [c4SliceBaseExpr]) = false

theorem witness_fieldSlice_wf_missingLayout :
    Expr.wf (c4Program []) Ty.unit c4Ctx 2
        (c4FieldSliceExpr "heads" (.slice false Ty.u16) c4BaseExpr) =
      false := by
  decide

theorem witness_fieldSlice_wf_nonArray :
    Expr.wf (c4Program c4ValidLayout) Ty.unit c4Ctx 2
        (c4FieldSliceExpr "other" (.slice false Ty.u16) c4BaseExpr) =
      false := by
  decide

theorem witness_fieldSlice_wf_shortSlot :
    Expr.wf (c4Program [("G", ⟨255, [("heads", 0)]⟩)]) Ty.unit c4Ctx 2
        (c4FieldSliceExpr "heads" (.slice false Ty.u16) c4BaseExpr) =
      false := by
  decide

theorem witness_fieldSlice_wf_wrongSliceType :
    Expr.wf (c4Program c4ValidLayout) Ty.unit c4Ctx 2
        (c4FieldSliceExpr "heads" (.slice true Ty.u16) c4BaseExpr) = false ∧
      Expr.wf (c4Program c4ValidLayout) Ty.unit c4Ctx 2
        (c4FieldSliceExpr "heads" (.slice false Ty.u8) c4BaseExpr) =
          false := by
  constructor <;> decide

theorem witness_fieldSlice_wf_nonPointerBase :
    Expr.wf (c4Program c4ValidLayout) Ty.unit c4EmptyCtx 2
        (c4FieldSliceExpr "heads" (.slice false Ty.u16)
          c4NonPtrBaseExpr) =
      false := by
  decide

theorem witness_fieldSlice_wf_nonStructPointerBase :
    Expr.wf (c4Program c4ValidLayout) Ty.unit c4NonStructPtrCtx 2
        (c4FieldSliceExpr "nope" (.slice false Ty.u16)
          c4NonStructPtrBaseExpr) =
      false := by
  decide

theorem witness_subslice_wf_directArray :
    Expr.wf (c4Program c4ValidLayout) Ty.unit c4ArrayCtx 2
        (.subslice s100 (.slice false Ty.u8) c4ArrayBaseExpr
          c4BoundExpr c4BoundExpr) =
      false := by
  decide

theorem witness_sliceToEnd_wf_badBase :
    Expr.wf (c4Program c4ValidLayout) Ty.unit c4Ctx 2
        (.builtin s100 (.slice false Ty.u8) .sliceToEnd
          [c4BaseExpr, c4BoundExpr]) =
      false := by
  decide

theorem witness_sliceToEnd_wf_badArity :
    Expr.wf (c4Program c4ValidLayout) Ty.unit c4SliceCtx 2
        (.builtin s100 (.slice false Ty.u8) .sliceToEnd [c4SliceBaseExpr]) =
        false ∧
      Expr.wf (c4Program c4ValidLayout) Ty.unit c4SliceCtx 2
        (.builtin s100 (.slice false Ty.u8) .sliceToEnd
          [c4SliceBaseExpr, c4BoundExpr, c4BoundExpr]) =
        false := by
  constructor <;> decide

#print axioms guardNoIndexGlobal_checked
#print axioms externBuiltinsPins_count
#print axioms externBuiltinsPins_digests
#print axioms encodeStatementFragment?
#print axioms fusedMemset_program_wf
#print axioms fusedMemcpy_program_wf
#print axioms dumpsMemset_program_wf
#print axioms fusedMemset_program_denotation
#print axioms fusedMemcpy_program_denotation
#print axioms evalFieldSlice_guard_heads
#print axioms dumpsMemset_program_denotation
#print axioms witness_fusedMemset_zero
#print axioms witness_fusedMemset_readOnly
#print axioms witness_fusedMemset_outOfBounds
#print axioms witness_fusedMemcpy_copy
#print axioms witness_fusedMemcpy_overlap
#print axioms witness_fusedMemcpy_uninitialized
#print axioms witness_dumpsMemset_heads
#print axioms witness_dumpsMemset_outOfBounds
#print axioms witness_dumpsMemset_readOnly_const
#print axioms witness_fieldSlice_wf_missingLayout
#print axioms witness_fieldSlice_wf_nonArray
#print axioms witness_fieldSlice_wf_shortSlot
#print axioms witness_fieldSlice_wf_wrongSliceType
#print axioms witness_fieldSlice_wf_nonPointerBase
#print axioms witness_fieldSlice_wf_nonStructPointerBase
#print axioms witness_subslice_wf_directArray
#print axioms witness_sliceToEnd_wf_badBase
#print axioms witness_sliceToEnd_wf_badArity

end Zjson.Theory.ZigSubset.SourceClosure
