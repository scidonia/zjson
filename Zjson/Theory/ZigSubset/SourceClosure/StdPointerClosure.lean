/-
Source-encoding closure evidence for the Z0 pointer and alignment wall rows:

* `Cursor.room` (`python/src/zigolean_dumps.zig:551-553`): the shipped
  `@intFromPtr(self.end) - @intFromPtr(self.p)` address difference is
  source-encoded into Z0 and denoted over packed pointer fields in the
  `Cursor` layout.
* `longDigits` (`python/src/zigolean_json_ext.zig:2908-2911`): the shipped
  `@ptrCast(@alignCast(raw + @sizeOf(PyObject) + @sizeOf(usize)))` is
  source-encoded into Z0; the explicit `alignCast` cast uses the core
  `CastKind.alignCast` identity, and the constant `@sizeOf` offsets evaluate
  against the program layout table. The denotation theorem carries the
  source object's 8-byte alignment precondition explicitly, so the target
  `u32` pointer is aligned for the modeled cast.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000


namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc SliceDesc)
open Zjson.Semantics.Model

private abbrev s100 : Span := ⟨0, 100⟩

private def closureSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Pinned source slices -/

/-- Exact text of `Cursor.room` (`python/src/zigolean_dumps.zig:551-553`),
sha256 `d87f9420e88c3d476c24584f14952ebd983df07c44e5e14565c4aea04ff7b6cd`. -/
def cursorRoomSourceText : String :=
  "    pub inline fn room(self: *const Cursor) usize {\n" ++
  "        return @intFromPtr(self.end) - @intFromPtr(self.p);\n" ++
  "    }\n"

def cursorRoomSha256 : String :=
  "d87f9420e88c3d476c24584f14952ebd983df07c44e5e14565c4aea04ff7b6cd"

/-- Exact text of `longDigits` (`python/src/zigolean_json_ext.zig:2908-2911`),
sha256 `7e2171f8113f1a080410f4afbfa6903b8b37267f559b9f4059f7457e629f7b7b`. -/
def longDigitsSourceText : String :=
  "fn longDigits(obj: *PyObject) [*]const u32 {\n" ++
  "    const raw: [*]const u8 = @ptrCast(obj);\n" ++
  "    return @ptrCast(@alignCast(raw + @sizeOf(PyObject) + @sizeOf(usize)));\n" ++
  "}\n"

def longDigitsSha256 : String :=
  "7e2171f8113f1a080410f4afbfa6903b8b37267f559b9f4059f7457e629f7b7b"

def stdPointerClosurePins : List SourcePin :=
  [ ⟨"Cursor.room", "python/src/zigolean_dumps.zig", 551, 553,
      cursorRoomSourceText, cursorRoomSha256⟩,
    ⟨"longDigits", "python/src/zigolean_json_ext.zig", 2908, 2911,
      longDigitsSourceText, longDigitsSha256⟩ ]

theorem stdPointerClosurePins_count : stdPointerClosurePins.length = 2 := by
  decide

private def closureDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem stdPointerClosurePins_digests :
    stdPointerClosurePins.all (fun p => closureDigestShape p.sha256) = true := by
  decide

/-! ## `Cursor.room` over the Cursor layout -/

/-- The shipped `Cursor` fields: buffer pointer, current cursor, end cursor. -/
def cursorClosureFields : List (String × Ty) :=
  [("buf", .ptr false .opaque), ("p", .manyPtr false Ty.u8),
   ("end", .manyPtr false Ty.u8)]

/-- The plain-struct `Cursor` type. -/
def cursorClosureTy : Ty := .strct "Cursor" false cursorClosureFields

/-- The externally supplied x86-64 plain-struct layout of `Cursor`: `buf` at
byte 0, `p` at 8, `end` at 16, size 24. -/
def cursorClosureEntry : LayoutEntry :=
  ⟨24, [("buf", 0), ("p", 8), ("end", 16)]⟩

def cursorClosureLayout : LayoutTable :=
  [("Cursor", cursorClosureEntry)]

private def cursorRoomCtx : EncCtx :=
  { types := [("Cursor", cursorClosureTy)],
    layout := cursorClosureLayout, spans := closureSpans }

def cursorRoomFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .ptr true cursorClosureTy⟩]
    ret := Ty.usize
    body :=
      .ret s100
        (.binop s100 Ty.usize .sub
          (.cast s100 .intFromPtr Ty.usize
            (.field s100 (.manyPtr false Ty.u8)
              (.local s100 0 (.ptr true cursorClosureTy)) "end"))
          (.cast s100 .intFromPtr Ty.usize
            (.field s100 (.manyPtr false Ty.u8)
              (.local s100 0 (.ptr true cursorClosureTy)) "p"))) }

def cursorRoomProgram : Program :=
  { funcs := [cursorRoomFunc], externs := [], asserts := [], entry := 0,
    layout := cursorClosureLayout, globals := [], tables := [] }

#guard (match encodeSourceExt? cursorRoomCtx cursorRoomSourceText with
  | some p =>
      p.funcs == cursorRoomProgram.funcs &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.entry == cursorRoomProgram.entry &&
        p.layout == cursorRoomProgram.layout &&
        p.globals == cursorRoomProgram.globals &&
        p.tables == cursorRoomProgram.tables
  | none => false)

/-- The helper fields of a `Cursor` allocation at identity 0: the packed
`p` address at byte 8 and the packed `end` address at byte 16, wholly
initialized. -/
def cursorPoolAlloc (pAddr endAddr : Nat) : Alloc :=
  { extent := 24
    bytes := fun j =>
      if j < 8 then 0
      else if j < 16 then UInt8.ofNat (Nat.shiftRight pAddr (8 * (j - 8)))
      else if j < 24 then UInt8.ofNat (Nat.shiftRight endAddr (8 * (j - 16)))
      else 0
    init := fun j => decide (j < 24) }

def cursorPoolHeap (pAddr endAddr : Nat) : Heap :=
  Heap.empty.setAlloc 0 (cursorPoolAlloc pAddr endAddr)

def cursorPoolState (pAddr endAddr : Nat) : State :=
  { initialState with heap := cursorPoolHeap pAddr endAddr }

def cursorSelfDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := false }

def cursorPtrDesc (addr : Nat) : PtrDesc :=
  { alloc := addr / 2 ^ 32, offset := addr % 2 ^ 32, elem := .u8,
    isConst := false, many := true }

private theorem cursorPoolHeap_lookup (pAddr endAddr : Nat) :
    (cursorPoolHeap pAddr endAddr).lookup 0 =
      some (cursorPoolAlloc pAddr endAddr) := by
  simp [cursorPoolHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem cursorPoolAlloc_readable (pAddr endAddr j : Nat) (hj : j < 24) :
    (cursorPoolAlloc pAddr endAddr).readable j = true := by
  simp [cursorPoolAlloc, Alloc.readable, Alloc.inBounds, hj]

private theorem cursorPoolAlloc_uninit (pAddr endAddr base k : Nat)
    (h : base + k ≤ 24) :
    Ptr.uninit? (cursorPoolAlloc pAddr endAddr) base k = none := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih =>
      have hk : base + k < 24 := by omega
      have hread : (cursorPoolAlloc pAddr endAddr).readable (base + k) = true :=
        cursorPoolAlloc_readable pAddr endAddr (base + k) hk
      simp [Ptr.uninit?, hread, ih base (by omega)]

private theorem cursorPoolAlloc_bytesNat_p (pAddr endAddr : Nat)
    (hp : pAddr < 2 ^ 64) :
    Ptr.bytesNat (cursorPoolAlloc pAddr endAddr) 8 8 = pAddr := by
  simp [Ptr.bytesNat, cursorPoolAlloc, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem cursorPoolAlloc_bytesNat_e (pAddr endAddr : Nat)
    (he : endAddr < 2 ^ 64) :
    Ptr.bytesNat (cursorPoolAlloc pAddr endAddr) 16 8 = endAddr := by
  simp [Ptr.bytesNat, cursorPoolAlloc, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem readVal_manyPtr_at
    (h : Heap) (alloc off val : Nat) (a : Alloc) (ic : Bool)
    (hlook : h.lookup alloc = some a)
    (hbound : off + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a off 8 = none)
    (hbytes : Ptr.bytesNat a off 8 = val)
    (hval : val < 2 ^ 64) :
    PtrOps.readVal?
        { alloc := alloc, offset := off,
          elem := Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8,
          isConst := ic, many := false } (.manyPtr false Ty.u8) h 0 =
      .ok (.manyPtr
        { alloc := val / 2 ^ 32, offset := val % 2 ^ 32,
          elem := Zjson.Core.Ty.u8, isConst := false, many := true } Ty.u8) := by
  let fd : PtrDesc :=
    { alloc := alloc, offset := off,
      elem := Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8,
      isConst := ic, many := false }
  have hcore : (Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hle : decide (off + 8 ≤ a.extent) = true := decide_eq_true hbound
  have hfault : Ptr.readFault? fd h 0 = none := by
    unfold Ptr.readFault?
    simp [fd, hlook, hcore, hle, huninit]
  have hread : Ptr.read? fd h 0 = .ok val := by
    unfold Ptr.read?
    simp [fd, hcore, hfault, hlook, hbytes]
  have hof : Val.ofIntAt? (.manyPtr false Ty.u8) val =
      some (.manyPtr
        { alloc := val / 2 ^ 32, offset := val % 2 ^ 32,
          elem := Zjson.Core.Ty.u8, isConst := false, many := true } Ty.u8) := by
    unfold Val.ofIntAt? Val.decodePackedPtr?
    simp [Ty.u8, Ty.toCoreTy?, hval]
  unfold PtrOps.readVal?
  simp [fd, Ty.byteSize?, Ty.toCoreTy?, hcore, hread, hof]

private theorem readCursorField_manyPtr
    (p : Program) (d : PtrDesc) (name : String) (h : Heap) (a : Alloc)
    (off val : Nat)
    (hlayout : p.layout.lookup "Cursor" = some cursorClosureEntry)
    (hfield : lookupPair? cursorClosureFields name = some (.manyPtr false Ty.u8))
    (hoff : lookupPair? cursorClosureEntry.offsets name = some off)
    (hsize : off + 8 ≤ cursorClosureEntry.size)
    (hlook : h.lookup d.alloc = some a)
    (hbound : d.offset + off + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a (d.offset + off) 8 = none)
    (hbytes : Ptr.bytesNat a (d.offset + off) 8 = val)
    (hval : val < 2 ^ 64) :
    readPtrField? p d cursorClosureTy name h =
      .ok (.manyPtr
        { alloc := val / 2 ^ 32, offset := val % 2 ^ 32,
          elem := Zjson.Core.Ty.u8, isConst := false, many := true } Ty.u8) := by
  let fd : PtrDesc :=
    { alloc := d.alloc, offset := d.offset + off,
      elem := Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8,
      isConst := d.isConst, many := false }
  have hvalRead : PtrOps.readVal? fd (.manyPtr false Ty.u8) h 0 =
      .ok (.manyPtr
        { alloc := val / 2 ^ 32, offset := val % 2 ^ 32,
          elem := Zjson.Core.Ty.u8, isConst := false, many := true } Ty.u8) := by
    have h := readVal_manyPtr_at h d.alloc (d.offset + off) val a d.isConst
      hlook hbound huninit hbytes hval
    simpa [fd] using h
  unfold readPtrField?
  simp [hfield, hlayout, hoff, hsize, cursorClosureTy, Ty.manyPtr,
    Ty.toCoreTy?, Ty.byteSize?, ptrFieldOK, liftAccessExcept, fd, hvalRead]

private theorem cursorRead_p (pAddr endAddr : Nat) (hp : pAddr < 2 ^ 64) :
    readPtrField? cursorRoomProgram cursorSelfDesc cursorClosureTy "p"
        (cursorPoolHeap pAddr endAddr) =
      .ok (.manyPtr (cursorPtrDesc pAddr) Ty.u8) := by
  have hlayout : cursorRoomProgram.layout.lookup "Cursor" =
      some cursorClosureEntry := by
    simp [cursorRoomProgram, cursorClosureLayout,
      LayoutTable.lookup, lookupPair?]
  have h := readCursorField_manyPtr cursorRoomProgram cursorSelfDesc "p"
    (cursorPoolHeap pAddr endAddr) (cursorPoolAlloc pAddr endAddr)
    8 pAddr hlayout
    (by simp [cursorClosureFields, lookupPair?])
    (by simp [cursorClosureEntry, lookupPair?])
    (by decide)
    (by simpa [cursorSelfDesc] using cursorPoolHeap_lookup pAddr endAddr)
    (by simp [cursorPoolAlloc, cursorSelfDesc])
    (by
      simpa [cursorSelfDesc] using
        cursorPoolAlloc_uninit pAddr endAddr 8 8 (by decide))
    (by
      simpa [cursorSelfDesc] using
        cursorPoolAlloc_bytesNat_p pAddr endAddr hp)
    hp
  simpa [cursorPtrDesc] using h

private theorem cursorRead_end (pAddr endAddr : Nat) (he : endAddr < 2 ^ 64) :
    readPtrField? cursorRoomProgram cursorSelfDesc cursorClosureTy "end"
        (cursorPoolHeap pAddr endAddr) =
      .ok (.manyPtr (cursorPtrDesc endAddr) Ty.u8) := by
  have hlayout : cursorRoomProgram.layout.lookup "Cursor" =
      some cursorClosureEntry := by
    simp [cursorRoomProgram, cursorClosureLayout,
      LayoutTable.lookup, lookupPair?]
  have h := readCursorField_manyPtr cursorRoomProgram cursorSelfDesc "end"
    (cursorPoolHeap pAddr endAddr) (cursorPoolAlloc pAddr endAddr)
    16 endAddr hlayout
    (by simp [cursorClosureFields, lookupPair?])
    (by simp [cursorClosureEntry, lookupPair?])
    (by decide)
    (by simpa [cursorSelfDesc] using cursorPoolHeap_lookup pAddr endAddr)
    (by simp [cursorPoolAlloc, cursorSelfDesc])
    (by
      simpa [cursorSelfDesc] using
        cursorPoolAlloc_uninit pAddr endAddr 16 8 (by decide))
    (by
      simpa [cursorSelfDesc] using
        cursorPoolAlloc_bytesNat_e pAddr endAddr he)
    he
  simpa [cursorPtrDesc] using h

private theorem ptrAddr?_packed (n : Nat) (hn : n < 2 ^ 64) :
    PtrOps.ptrAddr? (cursorPtrDesc n) = some n := by
  have h1 : n / 2 ^ 32 < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)]
    have hpow : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    omega
  have h2 : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt n (by decide)
  have hsum : n / 2 ^ 32 * 2 ^ 32 + n % 2 ^ 32 = n := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n (2 ^ 32)
  unfold PtrOps.ptrAddr?
  simp [cursorPtrDesc, h1, h2, hsum]

private theorem evalBin_sub_usize (m n : Nat) (hm : m < 2 ^ 64)
    (hn : n < 2 ^ 64) (hle : n ≤ m) :
    evalBin .sub (.scalar (.int false 64 m)) (.scalar (.int false 64 n)) =
      .ok (.scalar (.int false 64 (m - n))) := by
  have hsub : m - n < 2 ^ 64 := by omega
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?,
    Ty.usize, hle, hsub]

private theorem runTask_expr_field_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (ty : Ty)
    (x : LocalId) (bty : Ty) (name : String)
    (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st (.local s x bty)) =
      .ev (.ok (.singlePtr d elemTy) st1))
    (hread : readPtrField? p d elemTy name st1.heap = .ok v) :
    runTask p o (fuel + 1) (.expr st (.field s ty (.local s x bty) name)) =
      .ev (.ok v st1) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hread]

private theorem runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem evalCast_intFromPtr_manyPtr (d : PtrDesc) (elem : Ty) (addr : Nat)
    (haddr : PtrOps.ptrAddr? d = some addr) :
    evalCast .intFromPtr Ty.usize (.manyPtr d elem) =
      .ok (.scalar (.int false 64 addr)) := by
  simp [evalCast, Ty.usize, haddr]

theorem cursorRoom_program_wf : cursorRoomProgram.wf = true := by
  decide

theorem cursorRoom_program_denotation (pAddr endAddr : Nat)
    (hp : pAddr < 2 ^ 64) (he : endAddr < 2 ^ 64) (hle : pAddr ≤ endAddr) :
    ∃ v st, call cursorRoomProgram ExternOracle.never 7 0
        [.singlePtr cursorSelfDesc cursorClosureTy]
        (cursorPoolState pAddr endAddr) =
      .ok v st ∧
      v = .scalar (.int false 64 (endAddr - pAddr)) ∧
      st = cursorPoolState pAddr endAddr := by
  let p : Program := cursorRoomProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := cursorRoomFunc
  let arg : Val := .singlePtr cursorSelfDesc cursorClosureTy
  let st0 : State := cursorPoolState pAddr endAddr
  let penv : Env := Env.ofParams f.params [arg]
  let stEntry : State := { st0 with env := penv, defers := [] }
  let endVal : Val := .manyPtr (cursorPtrDesc endAddr) Ty.u8
  let pVal : Val := .manyPtr (cursorPtrDesc pAddr) Ty.u8
  let endScalar : Val := .scalar (.int false 64 endAddr)
  let pScalar : Val := .scalar (.int false 64 pAddr)
  let result : Val := .scalar (.int false 64 (endAddr - pAddr))
  have hpenv : penv = [⟨0, arg, .const⟩] := by
    simp [penv, arg, f, cursorRoomFunc, Env.ofParams,
      cursorSelfDesc, cursorClosureTy]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hbase1 : runTask p o 1
      (.expr stEntry (.local s100 0 (.ptr true cursorClosureTy))) =
      .ev (.ok arg stEntry) :=
    runTask_expr_local p o 0 stEntry s100 0 (.ptr true cursorClosureTy)
      ⟨0, arg, .const⟩ hlook0
  have hEndRead : readPtrField? p cursorSelfDesc cursorClosureTy "end"
      stEntry.heap = .ok endVal := by
    simpa [p, stEntry, st0, cursorPoolState, endVal] using
      cursorRead_end pAddr endAddr he
  have hEndField : runTask p o 2
      (.expr stEntry (.field s100 (.manyPtr false Ty.u8)
        (.local s100 0 (.ptr true cursorClosureTy)) "end")) =
      .ev (.ok endVal stEntry) :=
    runTask_expr_field_ptr p o 1 stEntry stEntry s100
      (.manyPtr false Ty.u8) 0 (.ptr true cursorClosureTy) "end"
      cursorSelfDesc cursorClosureTy endVal
      (by simpa [arg] using hbase1) hEndRead
  have hEndCast : evalCast .intFromPtr Ty.usize endVal = .ok endScalar := by
    simpa [endVal, endScalar] using
      evalCast_intFromPtr_manyPtr (cursorPtrDesc endAddr) Ty.u8 endAddr
        (ptrAddr?_packed endAddr he)
  have hEndBuiltin : runTask p o 3
      (.expr stEntry (.cast s100 .intFromPtr Ty.usize
        (.field s100 (.manyPtr false Ty.u8)
          (.local s100 0 (.ptr true cursorClosureTy)) "end"))) =
      .ev (.ok endScalar stEntry) :=
    runTask_expr_cast p o 2 stEntry s100 .intFromPtr Ty.usize _
      endVal stEntry endScalar hEndField hEndCast
  have hPRead : readPtrField? p cursorSelfDesc cursorClosureTy "p"
      stEntry.heap = .ok pVal := by
    simpa [p, stEntry, st0, cursorPoolState, pVal] using
      cursorRead_p pAddr endAddr hp
  have hPField : runTask p o 2
      (.expr stEntry (.field s100 (.manyPtr false Ty.u8)
        (.local s100 0 (.ptr true cursorClosureTy)) "p")) =
      .ev (.ok pVal stEntry) :=
    runTask_expr_field_ptr p o 1 stEntry stEntry s100
      (.manyPtr false Ty.u8) 0 (.ptr true cursorClosureTy) "p"
      cursorSelfDesc cursorClosureTy pVal
      (by simpa [arg] using hbase1) hPRead
  have hPCast : evalCast .intFromPtr Ty.usize pVal = .ok pScalar := by
    simpa [pVal, pScalar] using
      evalCast_intFromPtr_manyPtr (cursorPtrDesc pAddr) Ty.u8 pAddr
        (ptrAddr?_packed pAddr hp)
  have hPBuiltin : runTask p o 3
      (.expr stEntry (.cast s100 .intFromPtr Ty.usize
        (.field s100 (.manyPtr false Ty.u8)
          (.local s100 0 (.ptr true cursorClosureTy)) "p"))) =
      .ev (.ok pScalar stEntry) :=
    runTask_expr_cast p o 2 stEntry s100 .intFromPtr Ty.usize _
      pVal stEntry pScalar hPField hPCast
  have hsub : evalBin .sub endScalar pScalar = .ok result := by
    simpa [endScalar, pScalar, result] using
      evalBin_sub_usize endAddr pAddr he hp hle
  have hBin : runTask p o 4
      (.expr stEntry
        (.binop s100 Ty.usize .sub
          (.cast s100 .intFromPtr Ty.usize
            (.field s100 (.manyPtr false Ty.u8)
              (.local s100 0 (.ptr true cursorClosureTy)) "end"))
          (.cast s100 .intFromPtr Ty.usize
            (.field s100 (.manyPtr false Ty.u8)
              (.local s100 0 (.ptr true cursorClosureTy)) "p")))) =
      .ev (.ok result stEntry) :=
    runTask_expr_binop p o 3 stEntry s100 Ty.usize .sub _ _
      endScalar pScalar result hEndBuiltin hPBuiltin hsub
  have hRet : runTask p o 5
      (.stmt stEntry (.ret s100
        (.binop s100 Ty.usize .sub
          (.cast s100 .intFromPtr Ty.usize
            (.field s100 (.manyPtr false Ty.u8)
              (.local s100 0 (.ptr true cursorClosureTy)) "end"))
          (.cast s100 .intFromPtr Ty.usize
            (.field s100 (.manyPtr false Ty.u8)
              (.local s100 0 (.ptr true cursorClosureTy)) "p"))))) =
      .ex (.returned result stEntry) :=
    runTask_stmt_ret p o 4 stEntry s100 _ result stEntry hBin
  have hdefers : stEntry.defers = [] := rfl
  have hBlock : runTask p o 6
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned result stEntry) := by
    have hb : runTask p o 5
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned result stEntry) := by
      simpa [f, cursorRoomFunc, stEntry] using hRet
    have h := runTask_stmt_block_returned p o 4 stEntry f.span f.body
      result stEntry hb hdefers
    simpa [stEntry] using h
  have hfunc : p.func? 0 = some f := by
    simp [p, cursorRoomProgram, f, cursorRoomFunc, Program.func?]
  have hlen : ([arg] : List Val).length = f.params.length := by
    simp [arg, f, cursorRoomFunc]
  have hty : result.hasTy f.ret = true := by
    simp [result, f, cursorRoomFunc, Ty.usize, Val.hasTy, Val.ty?,
      ty_beq_self]
  have hCallRun : runTask p o 7 (.call 0 [arg] st0) =
      .run (.ok result
        { stEntry with env := st0.env, defers := st0.defers }) := by
    have hblockCall : runTask p o 6
        (.stmt { st0 with env := Env.ofParams f.params [arg], defers := [] }
          (Stmt.block f.span f.body)) =
        .ex (.returned result stEntry) := by
      simpa [stEntry, penv] using hBlock
    exact runTask_call_returned p o 6 0 [arg] st0 f result stEntry
      hfunc hlen hblockCall hty
  have hfinal : { stEntry with env := st0.env, defers := st0.defers } = st0 := by
    simp [stEntry, st0]
  have hCall : call p o 7 0 [arg] st0 = .ok result st0 := by
    simp only [call]
    rw [hCallRun]
    simp [hfinal, TaskRes.asRun]
  refine ⟨result, st0, ?_, rfl, rfl⟩
  simpa [p, o, arg, st0, cursorPoolState] using hCall

theorem witness_cursorRoom_16 :
    ∃ v st, call cursorRoomProgram ExternOracle.never 7 0
        [.singlePtr cursorSelfDesc cursorClosureTy]
        (cursorPoolState 0 16) =
      .ok v st ∧
      v = .scalar (.int false 64 16) ∧
      st = cursorPoolState 0 16 := by
  simpa using cursorRoom_program_denotation 0 16
    (by decide) (by decide) (by decide)

/-! ## `longDigits` with `@alignCast` and constant `@sizeOf` -/

def longDigitsPyObjectTy : Ty := .strct "PyObject" true []

def longDigitsClosureLayout : LayoutTable :=
  [("PyObject", ⟨16, [("ob_refcnt", 0), ("ob_type", 8)]⟩)]

private def longDigitsCtx : EncCtx :=
  { types := [("PyObject", longDigitsPyObjectTy)],
    layout := longDigitsClosureLayout, spans := closureSpans }

def longDigitsFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .ptr false longDigitsPyObjectTy⟩]
    ret := .manyPtr true Ty.u32
    body :=
      .decl s100 .const 1 (.manyPtr true Ty.u8)
        (.cast s100 .ptrCast (.manyPtr true Ty.u8)
          (.local s100 0 (.ptr false longDigitsPyObjectTy)))
        (.ret s100
          (.cast s100 .ptrCast (.manyPtr true Ty.u32)
            (.cast s100 .alignCast (.manyPtr true Ty.u8)
              (.binop s100 (.manyPtr true Ty.u8) .add
                (.binop s100 (.manyPtr true Ty.u8) .add
                  (.local s100 1 (.manyPtr true Ty.u8))
                  (.builtin s100 Ty.usize .sizeOf
                    [.typeRef s100 longDigitsPyObjectTy]))
                (.builtin s100 Ty.usize .sizeOf
                  [.typeRef s100 Ty.usize]))))) }

def longDigitsProgram : Program :=
  { funcs := [longDigitsFunc], externs := [], asserts := [], entry := 0,
    layout := longDigitsClosureLayout, globals := [], tables := [] }

#guard (match encodeSourceExt? longDigitsCtx longDigitsSourceText with
  | some p =>
      p.funcs == longDigitsProgram.funcs &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.entry == longDigitsProgram.entry &&
        p.layout == longDigitsProgram.layout &&
        p.globals == longDigitsProgram.globals &&
        p.tables == longDigitsProgram.tables
  | none => false)

private theorem runTask_expr_sizeOf (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (t : Ty) (n : Nat)
    (h : sizeOfTy p.layout t = some n) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s Ty.usize .sizeOf [.typeRef s t])) =
      .ev (.ok (.scalar (.int false 64 n)) st) := by
  rw [runTask.eq_def]
  simp [h]

private theorem runTask_stmt_decl (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    (v : Val) (st1 : State) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem evalBin_add_manyPtr_u8 (d : PtrDesc) (n : Nat)
    (helem : d.elem = Zjson.Core.Ty.u8)
    (hbound : d.offset + n ≤ SliceDesc.maxUsize) :
    evalBin .add (.manyPtr d Ty.u8) (.scalar (.int false 64 n)) =
      .ok (.manyPtr { d with offset := d.offset + n } Ty.u8) := by
  have hb : d.elem.bytes = 1 := by
    rw [helem]
    rfl
  have hle : d.offset + n * d.elem.bytes ≤ SliceDesc.maxUsize := by
    rw [hb, Nat.mul_one]
    exact hbound
  have hoff : d.offset + n * d.elem.bytes = d.offset + n := by
    rw [hb, Nat.mul_one]
  have hadd : PtrOps.add? d n = some { d with offset := d.offset + n } := by
    unfold PtrOps.add?
    simp only [hoff]
    simp [hbound]
  unfold evalBin
  simp [helem, Ty.u8, Ty.elemAddOK, Ty.byteSize?, hadd]

theorem longDigits_program_wf : longDigitsProgram.wf = true := by
  decide

theorem longDigits_program_denotation (alloc base : Nat)
    (halign : base % 8 = 0)
    (hbound : base + 24 ≤ SliceDesc.maxUsize) :
    ∃ v st, call longDigitsProgram ExternOracle.never 10 0
        [.singlePtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := false } longDigitsPyObjectTy]
        initialState =
      .ok v st ∧
      v = .manyPtr
        { alloc := alloc, offset := base + 24,
          elem := Zjson.Core.Ty.u32, isConst := true, many := true } Ty.u32 ∧
      st = initialState := by
  let p : Program := longDigitsProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := longDigitsFunc
  let objDesc : PtrDesc :=
    { alloc := alloc, offset := base, elem := .u8,
      isConst := false, many := false }
  let arg : Val := .singlePtr objDesc longDigitsPyObjectTy
  let penv : Env := Env.ofParams f.params [arg]
  let stEntry : State := { initialState with env := penv, defers := [] }
  let initExpr : Expr :=
    .cast s100 .ptrCast (.manyPtr true Ty.u8)
      (.local s100 0 (.ptr false longDigitsPyObjectTy))
  let rawDesc : PtrDesc :=
    { alloc := alloc, offset := base, elem := Zjson.Core.Ty.u8,
      isConst := true, many := true }
  let rawVal : Val := .manyPtr rawDesc Ty.u8
  let stRaw : State :=
    { stEntry with env := ⟨1, rawVal, .const⟩ :: stEntry.env }
  let rawDesc1 : PtrDesc := { rawDesc with offset := base + 16 }
  let rawVal1 : Val := .manyPtr rawDesc1 Ty.u8
  let rawDesc2 : PtrDesc := { rawDesc with offset := base + 24 }
  let rawVal2 : Val := .manyPtr rawDesc2 Ty.u8
  let result : Val :=
    .manyPtr
      { alloc := alloc, offset := base + 24,
        elem := Zjson.Core.Ty.u32, isConst := true, many := true } Ty.u32
  have hpenv : penv = [⟨0, arg, .const⟩] := by
    simp [penv, arg, f, longDigitsFunc, Env.ofParams,
      longDigitsPyObjectTy]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hInitLocal : runTask p o 6
      (.expr stEntry (.local s100 0 (.ptr false longDigitsPyObjectTy))) =
      .ev (.ok arg stEntry) :=
    runTask_expr_local p o 5 stEntry s100 0
      (.ptr false longDigitsPyObjectTy) ⟨0, arg, .const⟩ hlook0
  have hCastInit : evalCast .ptrCast (.manyPtr true Ty.u8) arg =
      .ok rawVal := by
    simp [arg, objDesc, rawVal, rawDesc, evalCast, Ty.u8, Ty.toCoreTy?]
  have hInitExpr : runTask p o 7
      (.expr stEntry initExpr) =
      .ev (.ok rawVal stEntry) :=
    runTask_expr_cast p o 6 stEntry s100 .ptrCast
      (.manyPtr true Ty.u8)
      (.local s100 0 (.ptr false longDigitsPyObjectTy))
      arg stEntry rawVal hInitLocal hCastInit
  have hlookRaw : Env.lookup stRaw.env 1 = some ⟨1, rawVal, .const⟩ := by
    simp [stRaw, stEntry, Env.lookup]
  have hRawLocal : runTask p o 2
      (.expr stRaw (.local s100 1 (.manyPtr true Ty.u8))) =
      .ev (.ok rawVal stRaw) :=
    runTask_expr_local p o 1 stRaw s100 1 (.manyPtr true Ty.u8)
      ⟨1, rawVal, .const⟩ hlookRaw
  have hSizeOfPy : sizeOfTy p.layout longDigitsPyObjectTy = some 16 := by
    simp [p, longDigitsProgram, longDigitsClosureLayout,
      longDigitsPyObjectTy, sizeOfTy, LayoutTable.lookup, lookupPair?]
  have hSizeOfU : sizeOfTy p.layout Ty.usize = some 8 := by
    simp [p, longDigitsProgram, longDigitsClosureLayout,
      sizeOfTy, Ty.usize, Ty.byteSize?]
  have hSizePy : runTask p o 2
      (.expr stRaw (.builtin s100 Ty.usize .sizeOf
        [.typeRef s100 longDigitsPyObjectTy])) =
      .ev (.ok (.scalar (.int false 64 16)) stRaw) :=
    runTask_expr_sizeOf p o 1 stRaw s100 longDigitsPyObjectTy 16 hSizeOfPy
  have hSizeU : runTask p o 3
      (.expr stRaw (.builtin s100 Ty.usize .sizeOf
        [.typeRef s100 Ty.usize])) =
      .ev (.ok (.scalar (.int false 64 8)) stRaw) :=
    runTask_expr_sizeOf p o 2 stRaw s100 Ty.usize 8 hSizeOfU
  have hadd1 : evalBin .add rawVal (.scalar (.int false 64 16)) =
      .ok rawVal1 := by
    have hbound1 : rawDesc.offset + 16 ≤ SliceDesc.maxUsize := by
      simp [rawDesc]
      omega
    have h := evalBin_add_manyPtr_u8 rawDesc 16 rfl hbound1
    simpa [rawVal, rawVal1, rawDesc1, rawDesc] using h
  have hBin1 : runTask p o 3
      (.expr stRaw
        (.binop s100 (.manyPtr true Ty.u8) .add
          (.local s100 1 (.manyPtr true Ty.u8))
          (.builtin s100 Ty.usize .sizeOf
            [.typeRef s100 longDigitsPyObjectTy]))) =
      .ev (.ok rawVal1 stRaw) :=
    runTask_expr_binop p o 2 stRaw s100 (.manyPtr true Ty.u8) .add _ _
      rawVal (.scalar (.int false 64 16)) rawVal1 hRawLocal hSizePy hadd1
  have hadd2 : evalBin .add rawVal1 (.scalar (.int false 64 8)) =
      .ok rawVal2 := by
    have hbound2 : rawDesc1.offset + 8 ≤ SliceDesc.maxUsize := by
      simp [rawDesc1, rawDesc]
      omega
    have h := evalBin_add_manyPtr_u8 rawDesc1 8 rfl hbound2
    simpa [rawVal1, rawVal2, rawDesc1, rawDesc2, rawDesc] using h
  have hBin2 : runTask p o 4
      (.expr stRaw
        (.binop s100 (.manyPtr true Ty.u8) .add
          (.binop s100 (.manyPtr true Ty.u8) .add
            (.local s100 1 (.manyPtr true Ty.u8))
            (.builtin s100 Ty.usize .sizeOf
              [.typeRef s100 longDigitsPyObjectTy]))
          (.builtin s100 Ty.usize .sizeOf
            [.typeRef s100 Ty.usize]))) =
      .ev (.ok rawVal2 stRaw) :=
    runTask_expr_binop p o 3 stRaw s100 (.manyPtr true Ty.u8) .add _ _
      rawVal1 (.scalar (.int false 64 8)) rawVal2 hBin1 hSizeU hadd2
  have hAlignCast : evalCast .alignCast (.manyPtr true Ty.u8) rawVal2 =
      .ok rawVal2 := by
    simp [evalCast]
  have hAlignExpr : runTask p o 5
      (.expr stRaw (.cast s100 .alignCast (.manyPtr true Ty.u8)
        (.binop s100 (.manyPtr true Ty.u8) .add
          (.binop s100 (.manyPtr true Ty.u8) .add
            (.local s100 1 (.manyPtr true Ty.u8))
            (.builtin s100 Ty.usize .sizeOf
              [.typeRef s100 longDigitsPyObjectTy]))
          (.builtin s100 Ty.usize .sizeOf
            [.typeRef s100 Ty.usize])))) =
      .ev (.ok rawVal2 stRaw) :=
    runTask_expr_cast p o 4 stRaw s100 .alignCast (.manyPtr true Ty.u8) _
      rawVal2 stRaw rawVal2 hBin2 hAlignCast
  have hPtrCast : evalCast .ptrCast (.manyPtr true Ty.u32) rawVal2 =
      .ok result := by
    simp [evalCast, rawVal2, rawDesc2, rawDesc, result, Ty.u32,
      Ty.toCoreTy?]
  have hRetExpr : runTask p o 6
      (.expr stRaw
        (.cast s100 .ptrCast (.manyPtr true Ty.u32)
          (.cast s100 .alignCast (.manyPtr true Ty.u8)
            (.binop s100 (.manyPtr true Ty.u8) .add
              (.binop s100 (.manyPtr true Ty.u8) .add
                (.local s100 1 (.manyPtr true Ty.u8))
                (.builtin s100 Ty.usize .sizeOf
                  [.typeRef s100 longDigitsPyObjectTy]))
              (.builtin s100 Ty.usize .sizeOf
                [.typeRef s100 Ty.usize]))))) =
      .ev (.ok result stRaw) :=
    runTask_expr_cast p o 5 stRaw s100 .ptrCast (.manyPtr true Ty.u32) _
      rawVal2 stRaw result hAlignExpr hPtrCast
  have hRetStmt : runTask p o 7
      (.stmt stRaw (.ret s100
        (.cast s100 .ptrCast (.manyPtr true Ty.u32)
          (.cast s100 .alignCast (.manyPtr true Ty.u8)
            (.binop s100 (.manyPtr true Ty.u8) .add
              (.binop s100 (.manyPtr true Ty.u8) .add
                (.local s100 1 (.manyPtr true Ty.u8))
                (.builtin s100 Ty.usize .sizeOf
                  [.typeRef s100 longDigitsPyObjectTy]))
              (.builtin s100 Ty.usize .sizeOf
                [.typeRef s100 Ty.usize])))))) =
      .ex (.returned result stRaw) :=
    runTask_stmt_ret p o 6 stRaw s100 _ result stRaw hRetExpr
  have hDecl : runTask p o 8
      (.stmt stEntry
        (.decl s100 .const 1 (.manyPtr true Ty.u8) initExpr
          (.ret s100
            (.cast s100 .ptrCast (.manyPtr true Ty.u32)
              (.cast s100 .alignCast (.manyPtr true Ty.u8)
                (.binop s100 (.manyPtr true Ty.u8) .add
                  (.binop s100 (.manyPtr true Ty.u8) .add
                    (.local s100 1 (.manyPtr true Ty.u8))
                    (.builtin s100 Ty.usize .sizeOf
                      [.typeRef s100 longDigitsPyObjectTy]))
                  (.builtin s100 Ty.usize .sizeOf
                    [.typeRef s100 Ty.usize]))))))) =
      .ex (.returned result stRaw) :=
    runTask_stmt_decl p o 7 stEntry s100 .const 1 (.manyPtr true Ty.u8)
      initExpr _ rawVal stEntry (.ex (.returned result stRaw))
      hInitExpr (by simpa [stRaw] using hRetStmt)
  have hdefers : stRaw.defers = [] := by simp [stRaw, stEntry]
  have hBlock : runTask p o 9
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned result stRaw) := by
    have hb : runTask p o 8
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned result stRaw) := by
      simpa [f, longDigitsFunc, stEntry] using hDecl
    have h := runTask_stmt_block_returned p o 7 stEntry f.span f.body
      result stRaw hb hdefers
    simpa [stEntry] using h
  have hfunc : p.func? 0 = some f := by
    simp [p, longDigitsProgram, f, longDigitsFunc, Program.func?]
  have hlen : ([arg] : List Val).length = f.params.length := by
    simp [arg, f, longDigitsFunc]
  have hty : result.hasTy f.ret = true := by
    simp [result, f, longDigitsFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hCallRun : runTask p o 10 (.call 0 [arg] initialState) =
      .run (.ok result
        { stRaw with env := initialState.env, defers := initialState.defers }) := by
    have hblockCall : runTask p o 9
        (.stmt { initialState with env := Env.ofParams f.params [arg], defers := [] }
          (Stmt.block f.span f.body)) =
        .ex (.returned result stRaw) := by
      simpa [stEntry, penv] using hBlock
    exact runTask_call_returned p o 9 0 [arg] initialState f result stRaw
      hfunc hlen hblockCall hty
  have hfinal : { stRaw with env := initialState.env, defers := initialState.defers } = initialState := by
    simp [stRaw, stEntry, initialState]
  have hCall : call p o 10 0 [arg] initialState =
      .ok result initialState := by
    simp only [call]
    rw [hCallRun]
    simp [hfinal, TaskRes.asRun]
  refine ⟨result, initialState, ?_, rfl, rfl⟩
  simpa [p, o, arg, objDesc] using hCall

theorem witness_longDigits_base0 :
    ∃ v st, call longDigitsProgram ExternOracle.never 10 0
        [.singlePtr
          { alloc := 0, offset := 0, elem := .u8,
            isConst := false, many := false } longDigitsPyObjectTy]
        initialState =
      .ok v st ∧
      v = .manyPtr
        { alloc := 0, offset := 24,
          elem := Zjson.Core.Ty.u32, isConst := true, many := true } Ty.u32 ∧
      st = initialState := by
  simpa using longDigits_program_denotation 0 0 (by decide) (by decide)

end Zjson.Theory.ZigSubset.SourceClosure
