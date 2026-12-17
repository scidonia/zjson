import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc SliceDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def bufferBaseSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Supplied Buffer plain-struct schema and layout fact -/

/-- The shipped `Owner` field schema (three pointers); no field of `Owner` is
read by `Buffer.base`. -/
def bufferOwnerTy : Ty :=
  .strct "Owner" false
    [("ctx", .ptr false .opaque),
     ("grow", .fnPtr
        [.ptr false .opaque, .optional (.manyPtr false Ty.u8),
         Ty.usize, Ty.usize]
        (.optional (.manyPtr false Ty.u8)) false),
     ("release", .fnPtr [.ptr false .opaque] .unit false)]

def bufferFields : List (String × Ty) :=
  [("storage", .array 512 Ty.u8),
   ("heap", .optional (.manyPtr false Ty.u8)),
   ("owner", .optional bufferOwnerTy),
   ("len", Ty.usize),
   ("cap", Ty.usize)]

def bufferTy : Ty := .strct "Buffer" false bufferFields

/-- Externally supplied x86-64 plain-struct layout of `Buffer`
(`storage` 0..512, `heap` 512..520, `owner` 520..552, `len` 552..560,
`cap` 560..568). -/
def bufferLayout : LayoutTable :=
  [("Buffer", ⟨568, [("storage", 0), ("heap", 512), ("owner", 520),
                      ("len", 552), ("cap", 560)]⟩)]

/-! ## Exact source pin -/

def bufferBaseSourceText : String :=
  "    inline fn base(self: *Buffer) [*]u8 {\n" ++
  "        return self.heap orelse @as([*]u8, @ptrCast(&self.storage));\n" ++
  "    }\n"

def bufferBaseSha256 : String :=
  "ec7cc5159409363df67c815c59c5843c0a2d4c95e7519b0ba52ac373a644d347"

def bufferBasePins : List SourcePin :=
  [⟨"Buffer.base", "python/src/zigolean_dumps.zig", 116, 118,
     bufferBaseSourceText, bufferBaseSha256⟩]

private def bufferBaseDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem bufferBasePins_count : bufferBasePins.length = 1 := by
  decide

theorem bufferBasePins_digests :
    bufferBasePins.all (fun p => bufferBaseDigestShape p.sha256) = true := by
  decide

/-! ## Recorded Z0 program and source encoding guard -/

def bufferBaseFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .ptr false bufferTy⟩]
    ret := .manyPtr false Ty.u8
    body :=
      .ret s100
        (.orelseE s100 (.manyPtr false Ty.u8)
          (.field s100 (.optional (.manyPtr false Ty.u8))
            (.local s100 0 (.ptr false bufferTy)) "heap")
          (.cast s100 .ascribe (.manyPtr false Ty.u8)
            (.cast s100 .ptrCast (.manyPtr false Ty.u8)
              (.addrOf s100 (.ptr false (.array 512 Ty.u8))
                (.field s100 (.array 512 Ty.u8)
                  (.local s100 0 (.ptr false bufferTy)) "storage"))))) }

def bufferBaseProgram : Program :=
  { funcs := [bufferBaseFunc], externs := [], asserts := [],
    entry := 0, layout := bufferLayout, globals := [], tables := [] }

private def bufferBaseCtx : EncCtx :=
  { types := [("Buffer", bufferTy), ("Owner", bufferOwnerTy)],
    layout := bufferLayout,
    spans := bufferBaseSpans }

#guard (match encodeSourceExt? bufferBaseCtx bufferBaseSourceText with
  | some p =>
      p.funcs == [bufferBaseFunc] &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.entry == bufferBaseProgram.entry &&
        p.layout == bufferBaseProgram.layout &&
        p.globals == bufferBaseProgram.globals &&
        p.tables == bufferBaseProgram.tables
  | none => false)

theorem bufferBase_program_wf : bufferBaseProgram.wf = true := by
  decide

private theorem ty_bne_self (t : Ty) : (t != t) = false := by
  have h : (t != t) = (!(t == t)) := rfl
  rw [h, ty_beq_self t]
  rfl

/-! ## State helpers and ownership witnesses -/

/-- The receiver allocation at `[base, base+568)` with the `heap` slot
`[base+512, base+520)` initialized to the little-endian 64-bit `slot`; all
other bytes (including `storage`) are uninitialized. -/
def bufferBaseAlloc (base slot : Nat) : Alloc :=
  { extent := base + 568
    bytes := fun j =>
      if base + 512 ≤ j ∧ j < base + 520 then
        UInt8.ofNat (Nat.shiftRight slot (8 * (j - (base + 512))))
      else 0
    init := fun j => decide (base + 512 ≤ j ∧ j < base + 520) }

def bufferBaseHeap (alloc base slot : Nat) : Heap :=
  Heap.empty.setAlloc alloc (bufferBaseAlloc base slot)

def bufferBaseState (alloc base slot : Nat) : State :=
  { initialState with heap := bufferBaseHeap alloc base slot }

def bufferBaseReceiver (alloc base : Nat) : Val :=
  .singlePtr
    { alloc := alloc, offset := base, elem := .u8,
      isConst := false, many := false } bufferTy

def bufferBaseEntryState (alloc base slot : Nat) : State :=
  { bufferBaseState alloc base slot with
      env := Env.ofParams bufferBaseFunc.params
        [bufferBaseReceiver alloc base],
      defers := [] }

theorem addrOfField_ok_spec
    (p : Program) (d : PtrDesc) (elemTy : Ty) (field : String)
    (fty : Ty) (v : Val)
    (h : addrOfField? p d elemTy field fty = .ok v) :
    ∃ (sn : String) (fts : List (String × Ty)) (sz off : Nat)
      (entry : LayoutEntry) (core : Zjson.Core.Ty),
      elemTy = .strct sn false fts ∧
      lookupPair? fts field = some fty ∧
      fty.byteSize? = some sz ∧
      addrOfFieldCore? fty = some core ∧
      p.layout.lookup sn = some entry ∧
      lookupPair? entry.offsets field = some off ∧
      off + sz ≤ entry.size ∧
      v = .singlePtr
        { alloc := d.alloc, offset := d.offset + off,
          elem := core, isConst := d.isConst, many := false } fty := by
  unfold addrOfField? at h
  cases elemTy with
  | strct sn isExtern fts =>
      cases isExtern with
      | true => simp at h
      | false =>
          simp only [Bool.false_eq_true, ite_false] at h
          cases hf : lookupPair? fts field with
          | none => simp [hf] at h
          | some dfty =>
              cases hl : p.layout.lookup sn with
              | none => simp [hf, hl] at h
              | some entry =>
                  cases hs : fty.byteSize? with
                  | none => simp [hf, hl, hs] at h
                  | some sz =>
                      cases hcore : addrOfFieldCore? fty with
                      | none => simp [hf, hl, hs, hcore] at h
                      | some core =>
                          simp only [hf, hl, hs, hcore] at h
                          cases hd : dfty != fty with
                          | true => simp [hd] at h
                          | false =>
                              simp only [hd, Bool.false_eq_true, ite_false] at h
                              cases hoff : lookupPair? entry.offsets field with
                              | none => simp [hoff] at h
                              | some off =>
                                  simp only [hoff] at h
                                  cases hle : decide (off + sz ≤ entry.size) with
                                  | false => simp [hle] at h
                                  | true =>
                                      simp only [hle, ite_true] at h
                                      have hbeq : (dfty == fty) = true := by
                                        have h' : (!(dfty == fty)) = false := hd
                                        simpa using h'
                                      have hdeq : dfty = fty := Ty.eq_sound hbeq
                                      refine ⟨sn, fts, sz, off, entry, core, rfl, ?_,
                                        ?_, ?_, ?_, ?_, ?_, ?_⟩
                                      · simp [hf, hdeq]
                                      · rfl
                                      · simp
                                      · simp [hl]
                                      · simp [hoff]
                                      · exact of_decide_eq_true hle
                                      · simp only [Except.ok.injEq] at h
                                        exact h.symm
  | _ => simp at h

theorem addrOfField_eval_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s sf : Span)
    (fty : Ty) (base : Expr) (field : String)
    (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elemTy) st'))
    (hconst : d.isConst = false)
    (hok : addrOfField? p d elemTy field fty = .ok v) :
    runTask p o (fuel + 1)
        (.expr st (.addrOf s (.ptr false fty)
          (.field sf fty base field))) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, ty_bne_self fty, hconst, hok]

theorem addrOfField_wf_iff
    (p : Program) (ret : Ty) (Γ : LocalCtx) (fuel : Nat)
    (s sf : Span) (fty : Ty) (base : Expr) (name : String) :
    Expr.wf p ret Γ (fuel + 1)
        (.addrOf s (.ptr false fty) (.field sf fty base name)) =
      (s.wf && ((.ptr false fty : Ty)).wf &&
        addrOfFieldOK p (.ptr false fty)
          (.field sf fty base name) &&
        Expr.wf p ret Γ fuel base) := by
  simp [Expr.wf, Bool.and_assoc]

private theorem bufferBaseHeap_lookup (alloc base slot : Nat) :
    (bufferBaseHeap alloc base slot).lookup alloc =
      some (bufferBaseAlloc base slot) := by
  simp [bufferBaseHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem bufferBaseEntry_env_lookup (alloc base slot : Nat) :
    Env.lookup (bufferBaseEntryState alloc base slot).env 0 =
      some ⟨0, bufferBaseReceiver alloc base, .const⟩ := by
  simp [bufferBaseEntryState, bufferBaseState, initialState,
    Env.lookup, Env.ofParams, bufferBaseFunc, bufferBaseReceiver]

private theorem bufferBaseAlloc_readable_heap (base slot j : Nat)
    (h1 : base + 512 ≤ j) (h2 : j < base + 520) :
    (bufferBaseAlloc base slot).readable j = true := by
  have hbound : j < (bufferBaseAlloc base slot).extent := by
    simp [bufferBaseAlloc]
    omega
  have hinit : (bufferBaseAlloc base slot).init j = true := by
    simp [bufferBaseAlloc, h1, h2]
  simp [Alloc.readable, Alloc.inBounds, hbound, hinit]

private theorem uninit?_none_of_readable_range (a : Alloc) (base n : Nat)
    (h : ∀ k, k < n → a.readable (base + k) = true) :
    Ptr.uninit? a base n = none := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
      have hk := h k (Nat.lt_succ_self k)
      simp [Ptr.uninit?, hk, ih base (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private theorem bufferBaseAlloc_uninit_heap (base slot : Nat) :
    Ptr.uninit? (bufferBaseAlloc base slot) (base + 512) 8 = none := by
  apply uninit?_none_of_readable_range
  intro k hk
  apply bufferBaseAlloc_readable_heap
  · omega
  · omega

private theorem bufferBaseAlloc_byte_heap (base slot k : Nat) (hk : k < 8) :
    (bufferBaseAlloc base slot).bytes (base + 512 + k) =
      UInt8.ofNat (Nat.shiftRight slot (8 * k)) := by
  have h1 : base + 512 ≤ base + 512 + k := by omega
  have h2 : base + 512 + k < base + 520 := by omega
  have hsub : base + 512 + k - (base + 512) = k := by omega
  simp [bufferBaseAlloc, h1, h2, hsub]

private theorem bytesNat_of_shiftBytes (a : Alloc) (base v : Nat) :
    ∀ n, (∀ j, j < n → a.bytes (base + j) =
        UInt8.ofNat (Nat.shiftRight v (8 * j))) →
      Ptr.bytesNat a base n = v % 2 ^ (8 * n) := by
  intro n
  induction n with
  | zero =>
      intro _
      simp [Ptr.bytesNat, Nat.mod_one]
  | succ n ih =>
      intro hb
      simp only [Ptr.bytesNat]
      rw [hb n (Nat.lt_succ_self n)]
      rw [ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))]
      simp only [UInt8.toNat_ofNat']
      rw [show Nat.shiftRight v (8 * n) = v / 2 ^ (8 * n) from
        Nat.shiftRight_eq_div_pow v (8 * n)]
      simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      rw [Nat.pow_mul, Nat.pow_mul]
      have hstep := Nat.mod_pow_succ (x := v) (b := 2 ^ 8) (k := n)
      rw [hstep]
      ac_rfl

private theorem bufferBaseAlloc_bytesNat_heap (base slot : Nat)
    (hslot : slot < 2 ^ 64) :
    Ptr.bytesNat (bufferBaseAlloc base slot) (base + 512) 8 = slot := by
  have hb : ∀ j, j < 8 → (bufferBaseAlloc base slot).bytes
      ((base + 512) + j) =
      UInt8.ofNat (Nat.shiftRight slot (8 * j)) := by
    intro j hj
    have h := bufferBaseAlloc_byte_heap base slot j hj
    simpa [Nat.add_assoc] using h
  have h := bytesNat_of_shiftBytes (bufferBaseAlloc base slot)
    (base + 512) slot 8 hb
  rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hslot] at h
  exact h

private theorem readPtrField_bufferBase_heap (alloc base slot : Nat)
    (hslot : slot < 2 ^ 64) :
    readPtrField? bufferBaseProgram
      { alloc := alloc, offset := base, elem := .u8, isConst := false,
        many := false }
      bufferTy "heap" (bufferBaseHeap alloc base slot) =
    .ok (.opt (.manyPtr false Ty.u8)
      (if slot = 0 then none
       else some (.manyPtr
         { alloc := (slot - 1) / 2 ^ 32,
           offset := (slot - 1) % 2 ^ 32,
           elem := .u8, isConst := false, many := true } Ty.u8))) := by
  let fd : PtrDesc :=
    { alloc := alloc, offset := base + 512,
      elem := Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8,
      isConst := false, many := false }
  have hlook : (bufferBaseHeap alloc base slot).lookup alloc =
      some (bufferBaseAlloc base slot) :=
    bufferBaseHeap_lookup alloc base slot
  have hbound : base + 512 + 8 ≤ (bufferBaseAlloc base slot).extent := by
    simp [bufferBaseAlloc]
  have hle : decide (base + 512 + 8 ≤
      (bufferBaseAlloc base slot).extent) = true := decide_eq_true hbound
  have huninit : Ptr.uninit? (bufferBaseAlloc base slot) (base + 512) 8 = none :=
    bufferBaseAlloc_uninit_heap base slot
  have hbytes : Ptr.bytesNat (bufferBaseAlloc base slot) (base + 512) 8 = slot :=
    bufferBaseAlloc_bytesNat_heap base slot hslot
  have hcore : (Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hfault : Ptr.readFault? fd (bufferBaseHeap alloc base slot) 0 = none := by
    simp [Ptr.readFault?, fd, hcore, hlook, hle, huninit]
  have hread : Ptr.read? fd (bufferBaseHeap alloc base slot) 0 = .ok slot := by
    simp [Ptr.read?, fd, hcore, hfault, hlook, hbytes]
  have hof : Val.ofIntAt? (.optional (.manyPtr false Ty.u8)) slot =
      some (.opt (.manyPtr false Ty.u8)
        (if slot = 0 then none
         else some (.manyPtr
           { alloc := (slot - 1) / 2 ^ 32,
             offset := (slot - 1) % 2 ^ 32,
             elem := .u8, isConst := false, many := true } Ty.u8))) := by
    by_cases h0 : slot = 0
    · subst h0
      simp [Val.ofIntAt?, ptrFieldOK, Ty.toCoreTy?, hslot]
    · have hn : slot - 1 < 2 ^ 64 := by omega
      simp [Val.ofIntAt?, ptrFieldOK, Ty.toCoreTy?, Val.decodePackedPtr?,
        h0, hslot, hn]
  have hval : PtrOps.readVal? fd (.optional (.manyPtr false Ty.u8))
      (bufferBaseHeap alloc base slot) 0 =
      .ok (.opt (.manyPtr false Ty.u8)
        (if slot = 0 then none
         else some (.manyPtr
           { alloc := (slot - 1) / 2 ^ 32,
             offset := (slot - 1) % 2 ^ 32,
             elem := .u8, isConst := false, many := true } Ty.u8))) := by
    simp [PtrOps.readVal?, fd, hcore, Ty.byteSize?,
      hread, hof]
  unfold readPtrField?
  simp [bufferBaseProgram, bufferTy, bufferFields, bufferLayout,
    LayoutTable.lookup, lookupPair?, Ty.byteSize?, Ty.toCoreTy?, ptrFieldOK,
    liftAccessExcept, fd, hval]

private theorem runTask_expr_field (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (ty : Ty)
    (base : Expr) (name : String) (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elemTy) st1))
    (hread : readPtrField? p d elemTy name st1.heap = .ok v) :
    runTask p o (fuel + 1) (.expr st (.field s ty base name)) =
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

private theorem runTask_expr_orelse_none (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (t : Ty) (e d : Expr)
    (h : runTask p o fuel (.expr st e) =
      .ev (.ok (.opt t none) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s t e d)) =
      runTask p o fuel (.expr st' d) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem runTask_expr_orelse_some (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (t : Ty) (e d : Expr) (v : Val)
    (h : runTask p o fuel (.expr st e) =
      .ev (.ok (.opt t (some v)) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s t e d)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

theorem bufferBase_program_denotation
    (alloc base slot : Nat) (hslot : slot < 2 ^ 64) :
    ∃ v st, call bufferBaseProgram ExternOracle.never 20 0
        [.singlePtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := false } bufferTy]
        (bufferBaseState alloc base slot) =
      .ok v st ∧
    v = (if slot = 0 then
          (.manyPtr
            { alloc := alloc, offset := base, elem := .u8,
              isConst := false, many := true } Ty.u8)
        else
          (.manyPtr
            { alloc := (slot - 1) / 2 ^ 32,
              offset := (slot - 1) % 2 ^ 32,
              elem := .u8, isConst := false, many := true } Ty.u8)) ∧
    st = bufferBaseState alloc base slot := by
  have hfunc : bufferBaseProgram.func? 0 = some bufferBaseFunc := by
    simp [bufferBaseProgram, Program.func?, bufferBaseFunc]
  have hslot64 : 2 ^ 32 + 9 < 2 ^ 64 := by decide
  let st0 : State := bufferBaseState alloc base slot
  let stEntry : State := bufferBaseEntryState alloc base slot
  let arg : Val :=
    .singlePtr
      { alloc := alloc, offset := base, elem := .u8,
        isConst := false, many := false } bufferTy
  let fieldExpr : Expr :=
    .field s100 (.optional (.manyPtr false Ty.u8))
      (.local s100 0 (.ptr false bufferTy)) "heap"
  let addrExpr : Expr :=
    .addrOf s100 (.ptr false (.array 512 Ty.u8))
      (.field s100 (.array 512 Ty.u8)
        (.local s100 0 (.ptr false bufferTy)) "storage")
  let cast1Expr : Expr :=
    .cast s100 .ptrCast (.manyPtr false Ty.u8) addrExpr
  let defaultExpr : Expr :=
    .cast s100 .ascribe (.manyPtr false Ty.u8) cast1Expr
  let orelseExpr : Expr :=
    .orelseE s100 (.manyPtr false Ty.u8) fieldExpr defaultExpr
  have hread := readPtrField_bufferBase_heap alloc base slot hslot
  have hloc15 : runTask bufferBaseProgram ExternOracle.never 15
      (.expr stEntry (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok (bufferBaseReceiver alloc base) stEntry) := by
    have h := runTask_expr_local bufferBaseProgram ExternOracle.never 14
      stEntry s100 0 (.ptr false bufferTy)
      ⟨0, bufferBaseReceiver alloc base, .const⟩
      (bufferBaseEntry_env_lookup alloc base slot)
    simpa using h
  have hfield : runTask bufferBaseProgram ExternOracle.never 16
      (.expr stEntry fieldExpr) =
      .ev (.ok (.opt (.manyPtr false Ty.u8)
        (if slot = 0 then none
         else some (.manyPtr
           { alloc := (slot - 1) / 2 ^ 32,
             offset := (slot - 1) % 2 ^ 32,
             elem := .u8, isConst := false, many := true } Ty.u8)))
        stEntry) := by
    have h := runTask_expr_field bufferBaseProgram ExternOracle.never 15
      stEntry stEntry s100 (.optional (.manyPtr false Ty.u8))
      (.local s100 0 (.ptr false bufferTy)) "heap"
      { alloc := alloc, offset := base, elem := .u8,
        isConst := false, many := false }
      bufferTy
      (.opt (.manyPtr false Ty.u8)
        (if slot = 0 then none
         else some (.manyPtr
           { alloc := (slot - 1) / 2 ^ 32,
             offset := (slot - 1) % 2 ^ 32,
             elem := .u8, isConst := false, many := true } Ty.u8)))
      (by simpa [bufferBaseReceiver] using hloc15) hread
    simpa [fieldExpr] using h
  have hfinish : ∀ (v : Val),
      (runTask bufferBaseProgram ExternOracle.never 17
        (.expr stEntry orelseExpr) = .ev (.ok v stEntry)) →
      (v.hasTy bufferBaseFunc.ret = true) →
      ∃ st, call bufferBaseProgram ExternOracle.never 20 0
          [.singlePtr
            { alloc := alloc, offset := base, elem := .u8,
              isConst := false, many := false } bufferTy]
          (bufferBaseState alloc base slot) =
        .ok v st ∧
      st = bufferBaseState alloc base slot := by
    intro v horelse hty
    have hret := runTask_stmt_ret bufferBaseProgram ExternOracle.never 17
      stEntry s100 orelseExpr v stEntry horelse
    have hde : { stEntry with defers := [] } = stEntry := by
      simp [stEntry, bufferBaseEntryState]
    have hblock := runTask_stmt_block_returned bufferBaseProgram
      ExternOracle.never 17 stEntry s100 (.ret s100 orelseExpr) v stEntry
      (by rw [hde]; exact hret) (by simp [stEntry, bufferBaseEntryState])
    have hcallrun := runTask_call_returned bufferBaseProgram ExternOracle.never
      19 0 [arg] st0 bufferBaseFunc v stEntry hfunc rfl hblock hty
    have hrest : { stEntry with env := st0.env, defers := st0.defers } = st0 := by
      simp [stEntry, st0, bufferBaseEntryState, bufferBaseState, initialState]
    refine ⟨st0, ?_, rfl⟩
    unfold call
    rw [hcallrun]
    simp [TaskRes.asRun, hrest, st0, stEntry]
  by_cases h0 : slot = 0
  · subst h0
    have hvF : runTask bufferBaseProgram ExternOracle.never 16
        (.expr stEntry fieldExpr) =
        .ev (.ok (.opt (.manyPtr false Ty.u8) none) stEntry) := by
      simpa [fieldExpr] using hfield
    have horelse17 : runTask bufferBaseProgram ExternOracle.never 17
        (.expr stEntry orelseExpr) =
        runTask bufferBaseProgram ExternOracle.never 16
          (.expr stEntry defaultExpr) :=
      runTask_expr_orelse_none bufferBaseProgram ExternOracle.never 16 stEntry
        stEntry s100 (.manyPtr false Ty.u8) fieldExpr defaultExpr hvF
    have hlocal13 : runTask bufferBaseProgram ExternOracle.never 13
        (.expr stEntry (.local s100 0 (.ptr false bufferTy))) =
        .ev (.ok (bufferBaseReceiver alloc base) stEntry) := by
      have h := runTask_expr_local bufferBaseProgram ExternOracle.never 12
        stEntry s100 0 (.ptr false bufferTy)
        ⟨0, bufferBaseReceiver alloc base, .const⟩
        (bufferBaseEntry_env_lookup alloc base 0)
      simpa using h
    have hok : addrOfField? bufferBaseProgram
        { alloc := alloc, offset := base, elem := .u8,
          isConst := false, many := false }
        bufferTy "storage" (.array 512 Ty.u8) =
        .ok (.singlePtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := false } (.array 512 Ty.u8)) := by
      have hne : ((.array 512 Ty.u8 : Ty) != .array 512 Ty.u8) = false :=
        ty_bne_self (.array 512 Ty.u8)
      simp [addrOfField?, addrOfFieldCore?, bufferBaseProgram, bufferTy,
        bufferFields, bufferLayout, LayoutTable.lookup, lookupPair?,
        Ty.byteSize?, hne]
    have haddr : runTask bufferBaseProgram ExternOracle.never 14
        (.expr stEntry addrExpr) =
        .ev (.ok (.singlePtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := false } (.array 512 Ty.u8))
          stEntry) := by
      have h := addrOfField_eval_ok bufferBaseProgram ExternOracle.never 13
        stEntry stEntry s100 s100 (.array 512 Ty.u8)
        (.local s100 0 (.ptr false bufferTy)) "storage"
        { alloc := alloc, offset := base, elem := .u8,
          isConst := false, many := false }
        bufferTy
        (.singlePtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := false } (.array 512 Ty.u8))
        (by simpa [bufferBaseReceiver] using hlocal13) rfl hok
      simpa [addrExpr] using h
    have hcast1_val : evalCast .ptrCast (.manyPtr false Ty.u8)
        (.singlePtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := false } (.array 512 Ty.u8)) =
        .ok (.manyPtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := true } Ty.u8) := by
      simp [evalCast, Ty.toCoreTy?]
    have hcast1 : runTask bufferBaseProgram ExternOracle.never 15
        (.expr stEntry cast1Expr) =
        .ev (.ok (.manyPtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := true } Ty.u8) stEntry) := by
      have h := runTask_expr_cast bufferBaseProgram ExternOracle.never 14
        stEntry s100 .ptrCast (.manyPtr false Ty.u8) addrExpr
        (.singlePtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := false } (.array 512 Ty.u8))
        stEntry
        (.manyPtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := true } Ty.u8)
        haddr hcast1_val
      simpa [cast1Expr] using h
    have hascribe_val : evalCast .ascribe (.manyPtr false Ty.u8)
        (.manyPtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := true } Ty.u8) =
        .ok (.manyPtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := true } Ty.u8) := by
      have hty : (Val.manyPtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := true } Ty.u8).hasTy
          (.manyPtr false Ty.u8) = true := by
        change ((some (.manyPtr false Ty.u8) : Option Ty) ==
          some (.manyPtr false Ty.u8)) = true
        exact ty_beq_self (.manyPtr false Ty.u8)
      simp [evalCast, hty]
    have hdefault : runTask bufferBaseProgram ExternOracle.never 16
        (.expr stEntry defaultExpr) =
        .ev (.ok (.manyPtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := true } Ty.u8) stEntry) := by
      have h := runTask_expr_cast bufferBaseProgram ExternOracle.never 15
        stEntry s100 .ascribe (.manyPtr false Ty.u8) cast1Expr
        (.manyPtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := true } Ty.u8)
        stEntry
        (.manyPtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := true } Ty.u8)
        hcast1 hascribe_val
      simpa [defaultExpr] using h
    have horelse : runTask bufferBaseProgram ExternOracle.never 17
        (.expr stEntry orelseExpr) =
        .ev (.ok (.manyPtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := true } Ty.u8) stEntry) := by
      rw [horelse17, hdefault]
    have hty : (Val.manyPtr
        { alloc := alloc, offset := base, elem := .u8,
          isConst := false, many := true } Ty.u8).hasTy
        bufferBaseFunc.ret = true := by
      change ((some (.manyPtr false Ty.u8) : Option Ty) ==
        some (.manyPtr false Ty.u8)) = true
      exact ty_beq_self (.manyPtr false Ty.u8)
    obtain ⟨st, hcall, hst⟩ := hfinish
      (Val.manyPtr
        { alloc := alloc, offset := base, elem := .u8,
          isConst := false, many := true } Ty.u8) horelse hty
    refine ⟨_, st, hcall, ?_, hst⟩
    simp
  · have hvF : runTask bufferBaseProgram ExternOracle.never 16
        (.expr stEntry fieldExpr) =
        .ev (.ok (.opt (.manyPtr false Ty.u8)
          (some (.manyPtr
            { alloc := (slot - 1) / 2 ^ 32,
              offset := (slot - 1) % 2 ^ 32,
              elem := .u8, isConst := false, many := true } Ty.u8)))
          stEntry) := by
      simpa [fieldExpr, h0] using hfield
    have horelse : runTask bufferBaseProgram ExternOracle.never 17
        (.expr stEntry orelseExpr) =
        .ev (.ok (.manyPtr
          { alloc := (slot - 1) / 2 ^ 32,
            offset := (slot - 1) % 2 ^ 32,
            elem := .u8, isConst := false, many := true } Ty.u8)
          stEntry) := by
      have h := runTask_expr_orelse_some bufferBaseProgram ExternOracle.never 16
        stEntry stEntry s100 (.manyPtr false Ty.u8) fieldExpr defaultExpr
        (Val.manyPtr
          { alloc := (slot - 1) / 2 ^ 32,
            offset := (slot - 1) % 2 ^ 32,
            elem := .u8, isConst := false, many := true } Ty.u8) hvF
      simpa [orelseExpr] using h
    have hty : (Val.manyPtr
        { alloc := (slot - 1) / 2 ^ 32,
          offset := (slot - 1) % 2 ^ 32,
          elem := .u8, isConst := false, many := true } Ty.u8).hasTy
        bufferBaseFunc.ret = true := by
      change ((some (.manyPtr false Ty.u8) : Option Ty) ==
        some (.manyPtr false Ty.u8)) = true
      exact ty_beq_self (.manyPtr false Ty.u8)
    obtain ⟨st, hcall, hst⟩ := hfinish
      (Val.manyPtr
        { alloc := (slot - 1) / 2 ^ 32,
          offset := (slot - 1) % 2 ^ 32,
          elem := .u8, isConst := false, many := true } Ty.u8)
      horelse hty
    refine ⟨_, st, hcall, ?_, hst⟩
    simp [h0]

theorem bufferBase_storage_within_alloc
    (alloc base slot : Nat) :
    (bufferBaseEntryState alloc base slot).heap.lookup alloc =
        some (bufferBaseAlloc base slot) ∧
      base + 512 ≤ (bufferBaseAlloc base slot).extent ∧
      runTask bufferBaseProgram ExternOracle.never 8
        (.expr (bufferBaseEntryState alloc base slot)
          (.addrOf s100 (.ptr false (.array 512 Ty.u8))
            (.field s100 (.array 512 Ty.u8)
              (.local s100 0 (.ptr false bufferTy)) "storage"))) =
        .ev (.ok
          (.singlePtr
            { alloc := alloc, offset := base, elem := .u8,
              isConst := false, many := false } (.array 512 Ty.u8))
          (bufferBaseEntryState alloc base slot)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [bufferBaseEntryState, bufferBaseState, bufferBaseHeap,
      Heap.setAlloc, Heap.lookup, Heap.empty]
  · simp [bufferBaseAlloc]
  · have hloc : runTask bufferBaseProgram ExternOracle.never 7
        (.expr (bufferBaseEntryState alloc base slot)
          (.local s100 0 (.ptr false bufferTy))) =
        .ev (.ok (bufferBaseReceiver alloc base)
          (bufferBaseEntryState alloc base slot)) := by
      have h := runTask_expr_local bufferBaseProgram ExternOracle.never 6
        (bufferBaseEntryState alloc base slot) s100 0
        (.ptr false bufferTy)
        ⟨0, bufferBaseReceiver alloc base, .const⟩
        (bufferBaseEntry_env_lookup alloc base slot)
      simpa using h
    have hok : addrOfField? bufferBaseProgram
        { alloc := alloc, offset := base, elem := .u8,
          isConst := false, many := false }
        bufferTy "storage" (.array 512 Ty.u8) =
        .ok (.singlePtr
          { alloc := alloc, offset := base, elem := .u8,
            isConst := false, many := false } (.array 512 Ty.u8)) := by
      have hne : ((.array 512 Ty.u8 : Ty) != .array 512 Ty.u8) = false :=
        ty_bne_self (.array 512 Ty.u8)
      simp [addrOfField?, addrOfFieldCore?, bufferBaseProgram, bufferTy,
        bufferFields, bufferLayout, LayoutTable.lookup, lookupPair?,
        Ty.byteSize?, hne]
    have h := addrOfField_eval_ok bufferBaseProgram ExternOracle.never 7
      (bufferBaseEntryState alloc base slot)
      (bufferBaseEntryState alloc base slot) s100 s100
      (.array 512 Ty.u8) (.local s100 0 (.ptr false bufferTy)) "storage"
      { alloc := alloc, offset := base, elem := .u8,
        isConst := false, many := false }
      bufferTy
      (.singlePtr
        { alloc := alloc, offset := base, elem := .u8,
          isConst := false, many := false } (.array 512 Ty.u8))
      (by simpa [bufferBaseReceiver] using hloc) rfl hok
    simpa using h

/-- A scalar `usize` field in a plain struct, laid out at offset 0 with size 8. -/
def scalarFieldBoxTy : Ty :=
  .strct "ScalarBox" false [("n", Ty.usize)]

def scalarFieldBoxLayout : LayoutTable :=
  [("ScalarBox", ⟨8, [("n", 0)]⟩)]

def scalarFieldBoxProgram : Program :=
  { funcs := [], externs := [], asserts := [], entry := 0,
    layout := scalarFieldBoxLayout, globals := [], tables := [] }

def scalarFieldBoxReceiver : Val :=
  .singlePtr
    { alloc := 0, offset := 0, elem := .u8,
      isConst := false, many := false } scalarFieldBoxTy

def scalarFieldBoxState : State :=
  { initialState with env := [⟨0, scalarFieldBoxReceiver, .const⟩] }

theorem witness_addrOfField_usize :
    runTask scalarFieldBoxProgram ExternOracle.never 4
        (.expr scalarFieldBoxState
          (.addrOf s100 (.ptr false Ty.usize)
            (.field s100 Ty.usize
              (.local s100 0 (.ptr false scalarFieldBoxTy)) "n"))) =
      .ev (.ok
        (.singlePtr
          { alloc := 0, offset := 0, elem := Zjson.Core.Ty.u64,
            isConst := false, many := false } Ty.usize)
        scalarFieldBoxState) ∧
      (Zjson.Core.Ty.u64).bytes = 8 ∧
      Ty.usize.byteSize? = some 8 := by
  have hloc : runTask scalarFieldBoxProgram ExternOracle.never 3
      (.expr scalarFieldBoxState
        (.local s100 0 (.ptr false scalarFieldBoxTy))) =
      .ev (.ok scalarFieldBoxReceiver scalarFieldBoxState) := by
    have h := runTask_expr_local scalarFieldBoxProgram ExternOracle.never 2
      scalarFieldBoxState s100 0 (.ptr false scalarFieldBoxTy)
      ⟨0, scalarFieldBoxReceiver, .const⟩
      (by simp [scalarFieldBoxState, Env.lookup])
    simpa using h
  have hok : addrOfField? scalarFieldBoxProgram
      { alloc := 0, offset := 0, elem := .u8, isConst := false,
        many := false }
      scalarFieldBoxTy "n" Ty.usize =
      .ok (.singlePtr
        { alloc := 0, offset := 0, elem := Zjson.Core.Ty.u64,
          isConst := false, many := false } Ty.usize) := by
    simp [addrOfField?, addrOfFieldCore?, scalarFieldBoxProgram,
      scalarFieldBoxTy, scalarFieldBoxLayout, LayoutTable.lookup,
      lookupPair?, Ty.byteSize?, Ty.toCoreTy?, ty_bne_self Ty.usize]
  refine ⟨?_, rfl, rfl⟩
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hloc, scalarFieldBoxReceiver, hok,
    ty_bne_self Ty.usize]

theorem witness_bufferBase_heapNull :
    ∃ v st, call bufferBaseProgram ExternOracle.never 20 0
        [bufferBaseReceiver 0 0]
        (bufferBaseState 0 0 0) =
      .ok v st ∧
    v = .manyPtr
      { alloc := 0, offset := 0, elem := .u8,
        isConst := false, many := true } Ty.u8 ∧
    st = bufferBaseState 0 0 0 := by
  obtain ⟨v, st, hcall, hv, hst⟩ :=
    bufferBase_program_denotation 0 0 0 (by decide)
  refine ⟨v, st, hcall, ?_, hst⟩
  rw [hv]
  simp

theorem witness_bufferBase_heapPresent :
    ∃ v st, call bufferBaseProgram ExternOracle.never 20 0
        [bufferBaseReceiver 0 0]
        (bufferBaseState 0 0 (2 ^ 32 + 9)) =
      .ok v st ∧
    v = .manyPtr
      { alloc := 1, offset := 8, elem := .u8,
        isConst := false, many := true } Ty.u8 ∧
    st = bufferBaseState 0 0 (2 ^ 32 + 9) := by
  obtain ⟨v, st, hcall, hv, hst⟩ :=
    bufferBase_program_denotation 0 0 (2 ^ 32 + 9) (by decide)
  have hdiv : (2 ^ 32 + 9 - 1) / 2 ^ 32 = 1 := by decide
  have hmod : (2 ^ 32 + 9 - 1) % 2 ^ 32 = 8 := by decide
  refine ⟨v, st, hcall, ?_, hst⟩
  rw [hv]
  simp [hdiv, hmod]

end Zjson.Theory.ZigSubset.SourceClosure
