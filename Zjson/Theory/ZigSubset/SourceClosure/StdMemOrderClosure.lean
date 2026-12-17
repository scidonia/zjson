/-
Source denotation of the shipped `decimalWithin53` and `decimalWithin64`
(`python/src/zigolean_dumps.zig:249-264`) slices under the Z0 source encoder.

The two functions strip one leading `-`, compare the body length against a
decimal limit literal, and on equal length use
`std.mem.order(u8, body, limit) != .gt`.  The source encoder lowers
`std.mem.order(u8, a, b)` to the `memOrder` builtin over two read-only byte
slices, encoding its `Order` result as `u8` codes (`lt = 0`, `eq = 1`,
`gt = 2`) so that the source comparison with `.gt` is an ordinary unsigned
equality test; string literals are represented as the read-only byte slices
the Z0 string-literal expression allocates.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.BuiltinMemoryClosure
import Zjson.Theory.ZigSubset.Encoder.DecimalTextSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (SliceDesc)
open Zjson.Theory.ZigSubset.Encoder

private abbrev s100 : Span := ⟨0, 100⟩

private def stdMemOrderSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Source pins -/

def stdMemOrderPins : List SourcePin :=
  [ ⟨"decimalWithin53", "python/src/zigolean_dumps.zig", 249, 254,
      Zjson.Theory.ZigSubset.Encoder.decimalWithin53SourceText,
      Zjson.Theory.ZigSubset.Encoder.decimalWithin53Sha256⟩,
    ⟨"decimalWithin64", "python/src/zigolean_dumps.zig", 259, 264,
      Zjson.Theory.ZigSubset.Encoder.decimalWithin64SourceText,
      Zjson.Theory.ZigSubset.Encoder.decimalWithin64Sha256⟩ ]

theorem stdMemOrderPins_count : stdMemOrderPins.length = 2 := by
  decide

private def stdMemOrderDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem stdMemOrderPins_digests :
    stdMemOrderPins.all (fun p => stdMemOrderDigestShape p.sha256) = true := by
  decide

private def dwSliceTy : Ty := .slice true Ty.u8

/-! ## Exact source encodings -/

def decimalWithin53Func : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, dwSliceTy⟩]
    ret := .bool
    body :=
      .decl s100 .const 1 dwSliceTy
        (.ifE s100 dwSliceTy
          (.binop s100 .bool .and
            (.binop s100 .bool .gt
              (.len s100 (.local s100 0 dwSliceTy))
              (.intLit s100 Ty.usize 0))
            (.binop s100 .bool .eq
              (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
                (.intLit s100 Ty.usize 0))
              (.intLit s100 Ty.u8 45)))
          (.builtin s100 dwSliceTy .sliceToEnd
            [.local s100 0 dwSliceTy, .intLit s100 Ty.usize 1])
          (.local s100 0 dwSliceTy))
        (.decl s100 .const 2 dwSliceTy
          (.strLit s100 "9007199254740991")
          (.seq s100
            (.ite s100
              (.binop s100 .bool .ne
                (.len s100 (.local s100 1 dwSliceTy))
                (.len s100 (.local s100 2 dwSliceTy)))
              (.ret s100
                (.binop s100 .bool .lt
                  (.len s100 (.local s100 1 dwSliceTy))
                  (.len s100 (.local s100 2 dwSliceTy))))
              (.skip s100))
            (.ret s100
              (.binop s100 .bool .ne
                (.builtin s100 Ty.u8 .memOrder
                  [.local s100 1 dwSliceTy, .local s100 2 dwSliceTy])
                (.intLit s100 Ty.u8 2))))) }

def decimalWithin53Program : Program :=
  { funcs := [decimalWithin53Func], externs := [], asserts := [],
    entry := 0, layout := [], globals := [], tables := [] }

def decimalWithin64Func : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, dwSliceTy⟩, ⟨s100, 1, .bool⟩]
    ret := .bool
    body :=
      .decl s100 .const 2 dwSliceTy
        (.ifE s100 dwSliceTy
          (.binop s100 .bool .and
            (.binop s100 .bool .gt
              (.len s100 (.local s100 0 dwSliceTy))
              (.intLit s100 Ty.usize 0))
            (.binop s100 .bool .eq
              (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
                (.intLit s100 Ty.usize 0))
              (.intLit s100 Ty.u8 45)))
          (.builtin s100 dwSliceTy .sliceToEnd
            [.local s100 0 dwSliceTy, .intLit s100 Ty.usize 1])
          (.local s100 0 dwSliceTy))
        (.decl s100 .const 3 dwSliceTy
          (.ifE s100 dwSliceTy
            (.local s100 1 .bool)
            (.strLit s100 "9223372036854775808")
            (.strLit s100 "18446744073709551615"))
          (.seq s100
            (.ite s100
              (.binop s100 .bool .ne
                (.len s100 (.local s100 2 dwSliceTy))
                (.len s100 (.local s100 3 dwSliceTy)))
              (.ret s100
                (.binop s100 .bool .lt
                  (.len s100 (.local s100 2 dwSliceTy))
                  (.len s100 (.local s100 3 dwSliceTy))))
              (.skip s100))
            (.ret s100
              (.binop s100 .bool .ne
                (.builtin s100 Ty.u8 .memOrder
                  [.local s100 2 dwSliceTy, .local s100 3 dwSliceTy])
                (.intLit s100 Ty.u8 2))))) }

def decimalWithin64Program : Program :=
  { funcs := [decimalWithin64Func], externs := [], asserts := [],
    entry := 0, layout := [], globals := [], tables := [] }

private def stdMemOrderCtx : EncCtx :=
  { spans := stdMemOrderSpans }

#guard (match encodeSourceExt? stdMemOrderCtx
      Zjson.Theory.ZigSubset.Encoder.decimalWithin53SourceText with
  | some p =>
      p.funcs == [decimalWithin53Func] &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.entry == decimalWithin53Program.entry &&
        p.layout == decimalWithin53Program.layout &&
        p.globals == decimalWithin53Program.globals &&
        p.tables == decimalWithin53Program.tables
  | none => false)

#guard (match encodeSourceExt? stdMemOrderCtx
      Zjson.Theory.ZigSubset.Encoder.decimalWithin64SourceText with
  | some p =>
      p.funcs == [decimalWithin64Func] &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.entry == decimalWithin64Program.entry &&
        p.layout == decimalWithin64Program.layout &&
        p.globals == decimalWithin64Program.globals &&
        p.tables == decimalWithin64Program.tables
  | none => false)

/-! ## Byte-order bridge -/

theorem byteOrderCode_byteLe (a b : List UInt8) :
    (Zjson.Theory.ZigSubset.byteOrderCode a b != 2) =
      Zjson.Theory.ZigSubset.Encoder.byteLe a b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => rfl
  | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
          by_cases hxy : x < y
          · simp [Zjson.Theory.ZigSubset.byteOrderCode,
              Zjson.Theory.ZigSubset.Encoder.byteLe,
              Zjson.Theory.ZigSubset.Encoder.byteOrder, hxy]
          · by_cases hyx : y < x
            · simp [Zjson.Theory.ZigSubset.byteOrderCode,
                Zjson.Theory.ZigSubset.Encoder.byteLe,
                Zjson.Theory.ZigSubset.Encoder.byteOrder, hxy, hyx]
            · simp [Zjson.Theory.ZigSubset.byteOrderCode,
                Zjson.Theory.ZigSubset.Encoder.byteLe,
                Zjson.Theory.ZigSubset.Encoder.byteOrder, hxy, hyx, ih ys]

theorem memOrderLe_byteLe (a b : List UInt8) :
    Zjson.Theory.ZigSubset.memOrderLe a b =
      Zjson.Theory.ZigSubset.Encoder.byteLe a b := by
  simpa [Zjson.Theory.ZigSubset.memOrderLe] using byteOrderCode_byteLe a b

/-! ## State helpers -/

def stdMemBytesOfList (bs : List UInt8) : Nat → UInt8 :=
  fun j => bs.getD j 0

def stdMemInputAlloc (pbytes : Nat → UInt8) (n : Nat) : Alloc :=
  { extent := n,
    bytes := fun j => if j < n then pbytes j else 0,
    init := fun j => decide (j < n) }

def stdMemInputState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { initialState with
      heap := Heap.empty.setAlloc 0 (stdMemInputAlloc pbytes n),
      nextAlloc := 1 }

def stdMemSliceArg (n : Nat) : Val :=
  .slice ⟨0, 0, n, Zjson.Core.AccessMode.readOnly⟩ Ty.u8

def stdMem53EndState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { stdMemInputState pbytes n with
      heap := (stdMemInputState pbytes n).heap.setAlloc 1
        (stringLitAlloc "9007199254740991"),
      nextAlloc := 2 }

def stdMem64LimitString (negative : Bool) : String :=
  if negative then "9223372036854775808" else "18446744073709551615"

def stdMem64EndState (pbytes : Nat → UInt8) (n : Nat) (negative : Bool) : State :=
  { stdMemInputState pbytes n with
      heap := (stdMemInputState pbytes n).heap.setAlloc 1
        (stringLitAlloc (stdMem64LimitString negative)),
      nextAlloc := 2 }

/-! ## Generic slice and list facts -/

private theorem stdMem_map_range_congr {α : Type} (len : Nat)
    (f g : Nat → α) (h : ∀ j < len, f j = g j) :
    (List.range len).map f = (List.range len).map g := by
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  exact h j hj

private theorem stdMem_map_range_getD (bs : List UInt8) :
    (List.range bs.length).map (fun j => bs.getD j 0) = bs := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi : i < bs.length := by simpa using hi2
    simp [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]

private theorem stdMem_map_range_bytesOfList (bs : List UInt8) :
    (List.range bs.length).map (stdMemBytesOfList bs) = bs := by
  unfold stdMemBytesOfList
  exact stdMem_map_range_getD bs

private theorem stdMem_range_map_tail (pbytes : Nat → UInt8) (n : Nat)
    (hn : 0 < n) :
    (List.range n).map pbytes =
      pbytes 0 :: (List.range (n - 1)).map (fun j => pbytes (j + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega, List.range_succ_eq_map,
    List.map_cons, List.map_map]
  rfl

private theorem stdMem_map_range_shift (pbytes : Nat → UInt8) (m : Nat) :
    (List.range m).map (fun j => pbytes (j + 1)) =
      (List.range m).map (fun j => pbytes (1 + j)) := by
  apply List.map_congr_left
  intro j _
  rw [Nat.add_comm]

private theorem stdMem_sliceBytesAux_general
    (h : Heap) (id : Nat) (a : Alloc) (hl : h.lookup id = some a)
    (off len : Nat) (mode : Zjson.Core.AccessMode)
    (hbound : off + len ≤ a.extent)
    (hinit : ∀ j, j < len → a.init (off + j) = true) :
    ∀ k, k ≤ len →
      sliceBytesAux ⟨id, off, len, mode⟩ h k =
        .ok ((List.range k).map (fun j => a.bytes (off + j))) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [sliceBytesAux]
  | succ k ih =>
      intro hk
      have hk' : k ≤ len := by omega
      have hklt : k < len := by omega
      have hrec : sliceBytesAux ⟨id, off, len, mode⟩ h (k + 1) =
          match sliceBytesAux ⟨id, off, len, mode⟩ h k with
          | .error f => .error f
          | .ok bs =>
              match SliceOps.byteAt? ⟨id, off, len, mode⟩ h k with
              | .error f => .error f
              | .ok b => .ok (bs ++ [b]) := rfl
      have hbyte : SliceOps.byteAt? ⟨id, off, len, mode⟩ h k =
          .ok (a.bytes (off + k)) := by
        simp [SliceOps.byteAt?, Slice.read?, Slice.readFault?, Slice.boundsFault?,
          Slice.stop, hl, hbound, hklt, hinit k hklt]
      rw [hrec, ih hk', hbyte]
      simp [List.range_succ]

private theorem stdMem_sliceBytes_general
    (h : Heap) (id : Nat) (a : Alloc) (hl : h.lookup id = some a)
    (off len : Nat) (mode : Zjson.Core.AccessMode)
    (hbound : off + len ≤ a.extent)
    (hinit : ∀ j, j < len → a.init (off + j) = true) :
    sliceBytes? ⟨id, off, len, mode⟩ h =
      .ok ((List.range len).map (fun j => a.bytes (off + j))) := by
  change sliceBytesAux ⟨id, off, len, mode⟩ h len =
    .ok ((List.range len).map (fun j => a.bytes (off + j)))
  exact stdMem_sliceBytesAux_general h id a hl off len mode hbound hinit
    len (Nat.le_refl len)

private theorem stdMem_sliceBytes_input_sub
    (h : Heap) (pbytes : Nat → UInt8) (n : Nat)
    (hl : h.lookup 0 = some (stdMemInputAlloc pbytes n))
    (off len : Nat) (mode : Zjson.Core.AccessMode)
    (hbound : off + len ≤ n) :
    sliceBytes? ⟨0, off, len, mode⟩ h =
      .ok ((List.range len).map (fun j => pbytes (off + j))) := by
  have hgen := stdMem_sliceBytes_general h 0 (stdMemInputAlloc pbytes n) hl
    off len mode (by simpa [stdMemInputAlloc] using hbound) ?_
  · rw [hgen]
    congr 1
    apply stdMem_map_range_congr
    intro j hj
    have hlt : off + j < n := by omega
    simp [stdMemInputAlloc, hlt]
  · intro j hj
    have hlt : off + j < n := by omega
    simp [stdMemInputAlloc, hlt]

private theorem stdMem_sliceBytes_stringLit
    (h : Heap) (id : Nat) (str : String)
    (hl : h.lookup id = some (stringLitAlloc str)) :
    sliceBytes? ⟨id, 0, (stringLitBytes str).length,
        Zjson.Core.AccessMode.readOnly⟩ h =
      .ok (stringLitBytes str) := by
  have hgen := stdMem_sliceBytes_general h id (stringLitAlloc str) hl
    0 (stringLitBytes str).length Zjson.Core.AccessMode.readOnly (by simp [stringLitAlloc])
    ?_
  · rw [hgen]
    congr 1
    simpa [stringLitAlloc] using stdMem_map_range_getD (stringLitBytes str)
  · intro j hj
    simp [stringLitAlloc, hj]

private theorem stdMem_stringLitBytes_limit53 :
    stringLitBytes "9007199254740991" = Zjson.Theory.ZigSubset.Encoder.limit53 := by
  decide

private theorem stdMem_stringLitBytes_limit64Neg :
    stringLitBytes "9223372036854775808" =
      Zjson.Theory.ZigSubset.Encoder.limit64Neg := by
  decide

private theorem stdMem_stringLitBytes_limit64Pos :
    stringLitBytes "18446744073709551615" =
      Zjson.Theory.ZigSubset.Encoder.limit64Pos := by
  decide

private theorem stdMem_readNat?_one
    (s : Slice) (h : Heap) (base : Nat) (b : UInt8)
    (hbyte : SliceOps.byteAt? s h base = .ok b)
    (hbase : base + 1 ≤ s.length) :
    SliceOps.readNat? s h base 1 = .ok b.toNat := by
  unfold SliceOps.readNat?
  rw [if_pos hbase]
  have hstep0 : SliceOps.readNatAux s h base 1 0 =
      match SliceOps.byteAt? s h base with
      | .error f => .error f
      | .ok b' =>
          match SliceOps.readNatAux s h base 1 1 with
          | .ok rest => .ok (Nat.shiftLeft b'.toNat (8 * 0) ||| rest)
          | .error f => .error f := by
    rw [SliceOps.readNatAux.eq_def]
    simp only [Nat.zero_lt_one, if_true, Nat.add_zero, Nat.zero_add,
      Nat.shiftLeft_eq, Nat.mul_zero]
    cases SliceOps.byteAt? s h base with
    | error f => rfl
    | ok b' => rfl
  have hstep1 : SliceOps.readNatAux s h base 1 1 = .ok 0 := by
    rw [SliceOps.readNatAux.eq_def]
    simp
  rw [hstep0, hbyte, hstep1]
  simp [Nat.shiftLeft_eq]

private theorem stdMem_slice_readElem_u8
    (h : Heap) (id : Nat) (a : Alloc) (hl : h.lookup id = some a)
    (off len : Nat) (mode : Zjson.Core.AccessMode)
    (hbound : off + len ≤ a.extent)
    (hinit : ∀ j, j < len → a.init (off + j) = true)
    (i : Nat) (hi : i < len) :
    SliceOps.readElem? ⟨id, off, len, mode⟩ Ty.u8 h i =
      .ok (.scalar (.int false 8 (a.bytes (off + i)).toNat)) := by
  have hnotptr : ptrFieldOK Ty.u8 = false := by decide
  have hsz : Ty.u8.byteSize? = some 1 := by decide
  have hcond : i + 1 ≤ len := by omega
  have hbyte : SliceOps.byteAt? ⟨id, off, len, mode⟩ h i =
      .ok (a.bytes (off + i)) := by
    simp [SliceOps.byteAt?, Slice.read?, Slice.readFault?, Slice.boundsFault?,
      Slice.stop, hl, hbound, hi, hinit i hi]
  have hnat := stdMem_readNat?_one ⟨id, off, len, mode⟩ h i
    (a.bytes (off + i)) hbyte hcond
  have hlt : (a.bytes (off + i)).toNat < 2 ^ 8 := by
    have h0 := (a.bytes (off + i)).toNat_lt
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    exact h0
  have hof : Val.ofIntAt? Ty.u8 (a.bytes (off + i)).toNat =
      some (.scalar (.int false 8 (a.bytes (off + i)).toNat)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8, hlt]
  simp [SliceOps.readElem?, hnotptr, hsz, hcond, hnat, hof]

private theorem stdMem_evalIndex_input_byte
    (h : Heap) (pbytes : Nat → UInt8) (n : Nat)
    (hlook : h.lookup 0 = some (stdMemInputAlloc pbytes n))
    (hn : 0 < n) :
    evalIndex h (stdMemSliceArg n) (.scalar (.int false 64 0)) =
      .ok (.scalar (.int false 8 (pbytes 0).toNat)) := by
  have hread := stdMem_slice_readElem_u8 h 0 (stdMemInputAlloc pbytes n) hlook
    0 n Zjson.Core.AccessMode.readOnly (by simpa [stdMemInputAlloc] using (Nat.le_refl n))
    ?_ 0 hn
  · have hbytes : (stdMemInputAlloc pbytes n).bytes (0 + 0) = pbytes 0 := by
      simp [stdMemInputAlloc, hn]
    rw [hbytes] at hread
    have hidx : (Val.scalar (.int false 64 0)).asNat? = some 0 := rfl
    simp [evalIndex, stdMemSliceArg, hidx, hread, liftAccessExcept]
  · intro j hj
    simp [stdMemInputAlloc, hj]

/-! ## Machine unfolding helpers -/

private theorem stdMem_runTask_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem stdMem_runTask_stmt_decl (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    (v : Val) (st1 : State) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem stdMem_runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem stdMem_runTask_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (v : Val) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = .ex (.returned v st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem stdMem_runTask_stmt_ite_true (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span)
    (condE : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbranch : runTask p o fuel (.stmt st tB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem stdMem_runTask_stmt_ite_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (condE : Expr) (tB eB : Stmt)
    (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool false)) st))
    (hbranch : runTask p o fuel (.stmt st eB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem stdMem_runTask_expr_strLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (str : String) :
    runTask p o (fuel + 1) (.expr st (.strLit s str)) =
      .ev (.ok (.slice ⟨st.nextAlloc, 0, (stringLitBytes str).length,
          Zjson.Core.AccessMode.readOnly⟩ Ty.u8)
        { st with
            heap := st.heap.setAlloc st.nextAlloc (stringLitAlloc str),
            nextAlloc := st.nextAlloc + 1 }) := by
  rw [runTask.eq_def]

private theorem stdMem_runTask_expr_len (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a : Expr)
    (d : SliceDesc) (elem : Ty) (sz : Nat) (st' : State)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.slice d elem) st'))
    (hsz : elem.byteSize? = some sz) (hsz0 : sz ≠ 0) :
    runTask p o (fuel + 1) (.expr st (.len s a)) =
      .ev (.ok (.scalar (.int false 64 (d.length / sz))) st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hsz, hsz0]

private theorem stdMem_runTask_expr_index (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (base idx : Expr)
    (vb vi : Val) (stb sti : State) (r : Val)
    (hb : runTask p o fuel (.expr st base) = .ev (.ok vb stb))
    (hi : runTask p o fuel (.expr stb idx) = .ev (.ok vi sti))
    (hev : evalIndex sti.heap vb vi = .ok r) :
    runTask p o (fuel + 1) (.expr st (.index s ty base idx)) =
      .ev (.ok r sti) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hb, hi, hev]

private theorem stdMem_byteOrderCode_lt_256 (a b : List UInt8) :
    Zjson.Theory.ZigSubset.byteOrderCode a b < 256 := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => decide
      | cons _ _ => simp [Zjson.Theory.ZigSubset.byteOrderCode]
  | cons x xs ih =>
      cases b with
      | nil => simp [Zjson.Theory.ZigSubset.byteOrderCode]
      | cons y ys =>
          simp only [Zjson.Theory.ZigSubset.byteOrderCode]
          split
          · omega
          · split
            · omega
            · exact ih ys

private theorem stdMem_runTask_expr_memOrder
    (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 st2 : State) (s : Span) (ty : Ty) (a b : Expr)
    (da db : SliceDesc) (ea eb : Ty)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok (.slice da ea) st1))
    (hb : runTask p o fuel (.expr st1 b) = .ev (.ok (.slice db eb) st2))
    (hea : ea = Ty.u8) (heb : eb = Ty.u8)
    (la lb : List UInt8)
    (hla : sliceBytes? da st2.heap = .ok la)
    (hlb : sliceBytes? db st2.heap = .ok lb) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s ty .memOrder [a, b])) =
      .ev (.ok (.scalar (.int false 8
        (Zjson.Theory.ZigSubset.byteOrderCode la lb))) st2) := by
  subst hea
  subst heb
  have hlt : Zjson.Theory.ZigSubset.byteOrderCode la lb < 2 ^ 8 := by
    have h0 := stdMem_byteOrderCode_lt_256 la lb
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    exact h0
  have hof : Val.ofIntAt? Ty.u8 (Zjson.Theory.ZigSubset.byteOrderCode la lb) =
      some (.scalar (.int false 8
        (Zjson.Theory.ZigSubset.byteOrderCode la lb))) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8, hlt]
  rw [runTask.eq_def]
  have hbool : (Ty.u8 == Ty.u8) = true := by
    change Ty.eq Ty.u8 Ty.u8 = true
    exact Ty.eq_refl Ty.u8
  simp [evalThen, TaskRes.asEval, ha, hb, hbool, hla, hlb, hof]

/-! ## Numeric and comparison helpers -/

private theorem stdMem_val_int_eq_decide (w x y : Nat) :
    (Val.scalar (.int false w x) == Val.scalar (.int false w y)) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h
    have hrefl :
        (Val.scalar (.int false w x) == Val.scalar (.int false w x)) = true :=
      Val.eq_refl _
    rw [hrefl]
    simp
  · have hvalne : Val.scalar (.int false w x) ≠ Val.scalar (.int false w y) := by
      intro hq
      injection hq with hsv
      injection hsv with _ _ hxy
      exact h hxy
    have hfalse :
        (Val.scalar (.int false w x) == Val.scalar (.int false w y)) = false := by
      cases hb : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) with
      | false => rfl
      | true => exact absurd (Val.eq_sound hb) hvalne
    rw [hfalse, decide_eq_false h]

private theorem stdMem_val_int_ne_decide (w x y : Nat) :
    (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      decide (x ≠ y) := by
  have h : (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      !(Val.scalar (.int false w x) == Val.scalar (.int false w y)) := rfl
  rw [h, stdMem_val_int_eq_decide]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hd : decide (x = y) = false := decide_eq_false hxy
    have hdn : decide (x ≠ y) = true := decide_eq_true hxy
    rw [hd, hdn]; rfl

private theorem stdMem_evalBin_eq_u (w a b : Nat) :
    evalBin .eq (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a = b)))) := by
  simp [evalBin, stdMem_val_int_eq_decide]

private theorem stdMem_evalBin_ne_u (w a b : Nat) :
    evalBin .ne (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a ≠ b)))) := by
  simp [evalBin, stdMem_val_int_ne_decide]

private theorem stdMem_evalBin_lt_u (w a b : Nat) :
    evalBin .lt (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a < b)))) := by
  simp [evalBin, Val.asNat?]

private theorem stdMem_evalBin_gt_u (w a b : Nat) :
    evalBin .gt (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (b < a)))) := by
  simp [evalBin, Val.asNat?]

private theorem stdMem_nat_ne_eq_decide (a b : Nat) :
    (a != b) = decide (a ≠ b) := by
  have h : (a != b) = !(a == b) := rfl
  rw [h]
  by_cases hxy : a = b
  · subst hxy; simp
  · have hbeq : (a == b) = false := by
      cases hb : (a == b) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) hxy
    simp [hbeq, hxy]

private theorem stdMem_uint8_eq_2d (b : UInt8) :
    decide (b.toNat = 45) = decide (b = 0x2D) := by
  have h2d : (0x2D : UInt8).toNat = 45 := by decide
  by_cases hb : b = 0x2D
  · subst hb
    simp [h2d]
  · have ht : b.toNat ≠ 45 := by
      intro h
      exact hb (UInt8.toNat_inj.mp (h.trans h2d.symm))
    simp [hb, ht]

private theorem stdMem_ofIntAt_usize_zero :
    Val.ofIntAt? Ty.usize 0 = some (.scalar (.int false 64 0)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize]

private theorem stdMem_ofIntAt_usize_one :
    Val.ofIntAt? Ty.usize 1 = some (.scalar (.int false 64 1)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize]

private theorem stdMem_ofIntAt_u8_45 :
    Val.ofIntAt? Ty.u8 45 = some (.scalar (.int false 8 45)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]

private theorem stdMem_ofIntAt_u8_2 :
    Val.ofIntAt? Ty.u8 2 = some (.scalar (.int false 8 2)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]

/-! ## Body selection expression -/

private abbrev stdMemBodyExpr : Expr :=
  .ifE s100 dwSliceTy
    (.binop s100 .bool .and
      (.binop s100 .bool .gt
        (.len s100 (.local s100 0 dwSliceTy))
        (.intLit s100 Ty.usize 0))
      (.binop s100 .bool .eq
        (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
          (.intLit s100 Ty.usize 0))
        (.intLit s100 Ty.u8 45)))
    (.builtin s100 dwSliceTy .sliceToEnd
      [.local s100 0 dwSliceTy, .intLit s100 Ty.usize 1])
    (.local s100 0 dwSliceTy)

private def stdMemBodyDesc (pbytes : Nat → UInt8) (n : Nat) : SliceDesc :=
  if 0 < n ∧ pbytes 0 = 0x2D then
    ⟨0, 1, n - 1, Zjson.Core.AccessMode.readOnly⟩
  else
    ⟨0, 0, n, Zjson.Core.AccessMode.readOnly⟩

private theorem stdMem_sliceBytes_bodyDesc
    (h : Heap) (pbytes : Nat → UInt8) (n : Nat)
    (hlook : h.lookup 0 = some (stdMemInputAlloc pbytes n)) :
    sliceBytes? (stdMemBodyDesc pbytes n) h =
      .ok (Zjson.Theory.ZigSubset.Encoder.stripMinus
        ((List.range n).map pbytes)) := by
  by_cases hc : 0 < n ∧ pbytes 0 = 0x2D
  · have hd : stdMemBodyDesc pbytes n =
        ⟨0, 1, n - 1, Zjson.Core.AccessMode.readOnly⟩ := by
      simp [stdMemBodyDesc, hc]
    rw [hd]
    have hbound : 1 + (n - 1) ≤ n := by omega
    rw [stdMem_sliceBytes_input_sub h pbytes n hlook 1 (n - 1)
      Zjson.Core.AccessMode.readOnly hbound]
    have htail := stdMem_range_map_tail pbytes n hc.1
    have hshift := stdMem_map_range_shift pbytes (n - 1)
    rw [← hshift, htail, hc.2]
    simp [Zjson.Theory.ZigSubset.Encoder.stripMinus]
  · have hd : stdMemBodyDesc pbytes n =
        ⟨0, 0, n, Zjson.Core.AccessMode.readOnly⟩ := by
      simp [stdMemBodyDesc, hc]
    rw [hd]
    rw [stdMem_sliceBytes_input_sub h pbytes n hlook 0 n
      Zjson.Core.AccessMode.readOnly (by omega)]
    have hshift0 : (List.range n).map (fun j => pbytes (0 + j)) =
        (List.range n).map pbytes := by
      apply stdMem_map_range_congr
      intro j _
      rw [Nat.zero_add]
    rw [hshift0]
    cases n with
    | zero =>
        simp [Zjson.Theory.ZigSubset.Encoder.stripMinus]
    | succ k =>
        have hnpos : 0 < k + 1 := by omega
        have hne : pbytes 0 ≠ 0x2D := by
          intro he
          exact hc ⟨hnpos, he⟩
        rw [stdMem_range_map_tail pbytes (k + 1) hnpos]
        simp [Zjson.Theory.ZigSubset.Encoder.stripMinus, hne]

private theorem stdMem_bodyDesc_length (pbytes : Nat → UInt8) (n : Nat) :
    (stdMemBodyDesc pbytes n).length =
      (Zjson.Theory.ZigSubset.Encoder.stripMinus
        ((List.range n).map pbytes)).length := by
  by_cases hc : 0 < n ∧ pbytes 0 = 0x2D
  · have hd : stdMemBodyDesc pbytes n =
        ⟨0, 1, n - 1, Zjson.Core.AccessMode.readOnly⟩ := by
      simp [stdMemBodyDesc, hc]
    rw [hd]
    rw [stdMem_range_map_tail pbytes n hc.1, hc.2]
    simp [Zjson.Theory.ZigSubset.Encoder.stripMinus]
  · have hd : stdMemBodyDesc pbytes n =
        ⟨0, 0, n, Zjson.Core.AccessMode.readOnly⟩ := by
      simp [stdMemBodyDesc, hc]
    rw [hd]
    cases n with
    | zero => simp [Zjson.Theory.ZigSubset.Encoder.stripMinus]
    | succ k =>
        have hnpos : 0 < k + 1 := by omega
        have hne : pbytes 0 ≠ 0x2D := by
          intro he
          exact hc ⟨hnpos, he⟩
        rw [stdMem_range_map_tail pbytes (k + 1) hnpos]
        simp [Zjson.Theory.ZigSubset.Encoder.stripMinus, hne]

private theorem stdMemBodyExpr_eval
    (p : Program) (o : ExternOracle) (pbytes : Nat → UInt8) (n : Nat)
    (st : State)
    (hlook0 : st.env.lookup 0 = some ⟨0, stdMemSliceArg n, .const⟩)
    (hheap0 : st.heap.lookup 0 = some (stdMemInputAlloc pbytes n)) :
    runTask p o 125 (.expr st stdMemBodyExpr) =
      .ev (.ok (.slice (stdMemBodyDesc pbytes n) Ty.u8) st) := by
  have hlocal0 : ∀ f : Nat,
      runTask p o (f + 1) (.expr st (.local s100 0 dwSliceTy)) =
        .ev (.ok (stdMemSliceArg n) st) := by
    intro f
    exact runTask_expr_local p o f st s100 0 dwSliceTy
      ⟨0, stdMemSliceArg n, .const⟩ hlook0
  have hlen0 : runTask p o 122
      (.expr st (.len s100 (.local s100 0 dwSliceTy))) =
      .ev (.ok (.scalar (.int false 64 n)) st) := by
    have hloc := hlocal0 120
    have h := stdMem_runTask_expr_len p o 121 st s100
      (.local s100 0 dwSliceTy)
      ⟨0, 0, n, Zjson.Core.AccessMode.readOnly⟩ Ty.u8 1 st hloc
      (by decide) (by decide)
    simpa [stdMemSliceArg] using h
  have hint0 : runTask p o 122
      (.expr st (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st) :=
    runTask_expr_intLit p o 121 st s100 Ty.usize 0
      (.scalar (.int false 64 0)) stdMem_ofIntAt_usize_zero
  have hleft : runTask p o 123
      (.expr st
        (.binop s100 .bool .gt
          (.len s100 (.local s100 0 dwSliceTy))
          (.intLit s100 Ty.usize 0))) =
      .ev (.ok (.scalar (.bool (decide (0 < n)))) st) :=
    runTask_expr_binop p o 122 st s100 .bool .gt
      (.len s100 (.local s100 0 dwSliceTy))
      (.intLit s100 Ty.usize 0)
      (.scalar (.int false 64 n)) (.scalar (.int false 64 0))
      (.scalar (.bool (decide (0 < n)))) hlen0 hint0
      (stdMem_evalBin_gt_u 64 n 0)
  by_cases hn : 0 < n
  · have hidx : runTask p o 122
        (.expr st
          (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
            (.intLit s100 Ty.usize 0))) =
        .ev (.ok (.scalar (.int false 8 (pbytes 0).toNat)) st) := by
      have hbase := hlocal0 120
      have hidx0 : runTask p o 121
          (.expr st (.intLit s100 Ty.usize 0)) =
          .ev (.ok (.scalar (.int false 64 0)) st) :=
        runTask_expr_intLit p o 120 st s100 Ty.usize 0
          (.scalar (.int false 64 0)) stdMem_ofIntAt_usize_zero
      exact stdMem_runTask_expr_index p o 121 st s100 Ty.u8
        (.local s100 0 dwSliceTy) (.intLit s100 Ty.usize 0)
        (stdMemSliceArg n) (.scalar (.int false 64 0)) st st
        (.scalar (.int false 8 (pbytes 0).toNat))
        hbase hidx0 (stdMem_evalIndex_input_byte st.heap pbytes n hheap0 hn)
    have hint45 : runTask p o 122
        (.expr st (.intLit s100 Ty.u8 45)) =
        .ev (.ok (.scalar (.int false 8 45)) st) :=
      runTask_expr_intLit p o 121 st s100 Ty.u8 45
        (.scalar (.int false 8 45)) stdMem_ofIntAt_u8_45
    have hright : runTask p o 123
        (.expr st
          (.binop s100 .bool .eq
            (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
              (.intLit s100 Ty.usize 0))
            (.intLit s100 Ty.u8 45))) =
        .ev (.ok (.scalar (.bool (decide (pbytes 0 = 0x2D)))) st) := by
      have h := runTask_expr_binop p o 122 st s100 .bool .eq
        (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
          (.intLit s100 Ty.usize 0))
        (.intLit s100 Ty.u8 45)
        (.scalar (.int false 8 (pbytes 0).toNat))
        (.scalar (.int false 8 45))
        (.scalar (.bool (decide ((pbytes 0).toNat = 45))))
        hidx hint45 (stdMem_evalBin_eq_u 8 (pbytes 0).toNat 45)
      simpa [stdMem_uint8_eq_2d (pbytes 0)] using h
    have hleftTrue : runTask p o 123
        (.expr st
          (.binop s100 .bool .gt
            (.len s100 (.local s100 0 dwSliceTy))
            (.intLit s100 Ty.usize 0))) =
        .ev (.ok (.scalar (.bool true)) st) := by
      simpa [decide_eq_true hn] using hleft
    have hcond : runTask p o 124
        (.expr st
          (.binop s100 .bool .and
            (.binop s100 .bool .gt
              (.len s100 (.local s100 0 dwSliceTy))
              (.intLit s100 Ty.usize 0))
            (.binop s100 .bool .eq
              (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
                (.intLit s100 Ty.usize 0))
              (.intLit s100 Ty.u8 45)))) =
        .ev (.ok (.scalar (.bool (decide (pbytes 0 = 0x2D)))) st) :=
      runTask_binop_and_true p o 123 st st st s100 .bool
        (.binop s100 .bool .gt
          (.len s100 (.local s100 0 dwSliceTy))
          (.intLit s100 Ty.usize 0))
        (.binop s100 .bool .eq
          (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
            (.intLit s100 Ty.usize 0))
          (.intLit s100 Ty.u8 45))
        (decide (pbytes 0 = 0x2D)) hleftTrue hright
    by_cases hb : pbytes 0 = 0x2D
    · have hcondT : runTask p o 124
          (.expr st
            (.binop s100 .bool .and
              (.binop s100 .bool .gt
                (.len s100 (.local s100 0 dwSliceTy))
                (.intLit s100 Ty.usize 0))
              (.binop s100 .bool .eq
                (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
                  (.intLit s100 Ty.usize 0))
                (.intLit s100 Ty.u8 45)))) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [decide_eq_true hb] using hcond
      have hbase : runTask p o 123
          (.expr st (.local s100 0 dwSliceTy)) =
          .ev (.ok (stdMemSliceArg n) st) := hlocal0 122
      have hlo : runTask p o 123
          (.expr st (.intLit s100 Ty.usize 1)) =
          .ev (.ok (.scalar (.int false 64 1)) st) :=
        runTask_expr_intLit p o 122 st s100 Ty.usize 1
          (.scalar (.int false 64 1)) stdMem_ofIntAt_usize_one
      have hslice : Slice.subslice?
          ⟨0, 0, n, Zjson.Core.AccessMode.readOnly⟩ (1 * 1) n =
          .ok ⟨0, 1, n - 1, Zjson.Core.AccessMode.readOnly⟩ := by
          have hne : n ≠ 0 := by omega
          simp [Slice.subslice?, Slice.subBounds, hne]
      have hthen := runTask_expr_sliceToEnd p o 123 st st st s100 dwSliceTy
        (.local s100 0 dwSliceTy) (.intLit s100 Ty.usize 1)
        ⟨0, 0, n, Zjson.Core.AccessMode.readOnly⟩ Ty.u8
        (.scalar (.int false 64 1)) 1 hbase hlo rfl
      have hthen' : runTask p o 124
          (.expr st
            (.builtin s100 dwSliceTy .sliceToEnd
              [.local s100 0 dwSliceTy, .intLit s100 Ty.usize 1])) =
          .ev (.ok (.slice ⟨0, 1, n - 1,
            Zjson.Core.AccessMode.readOnly⟩ Ty.u8) st) := by
        have hsz1 : Ty.u8.byteSize? = some 1 := by decide
        rw [hthen]
        simp only [hsz1]
        rw [hslice]
      have hdesc : stdMemBodyDesc pbytes n =
          ⟨0, 1, n - 1, Zjson.Core.AccessMode.readOnly⟩ := by
        simp [stdMemBodyDesc, hn, hb]
      have hif := runTask_expr_ifE_true p o 124 st s100 dwSliceTy
        (.binop s100 .bool .and
          (.binop s100 .bool .gt
            (.len s100 (.local s100 0 dwSliceTy))
            (.intLit s100 Ty.usize 0))
          (.binop s100 .bool .eq
            (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
              (.intLit s100 Ty.usize 0))
            (.intLit s100 Ty.u8 45)))
        (.builtin s100 dwSliceTy .sliceToEnd
          [.local s100 0 dwSliceTy, .intLit s100 Ty.usize 1])
        (.local s100 0 dwSliceTy)
        st st (.slice ⟨0, 1, n - 1, Zjson.Core.AccessMode.readOnly⟩ Ty.u8)
        hcondT hthen'
      simpa [hdesc] using hif
    · have hcondF : runTask p o 124
          (.expr st
            (.binop s100 .bool .and
              (.binop s100 .bool .gt
                (.len s100 (.local s100 0 dwSliceTy))
                (.intLit s100 Ty.usize 0))
              (.binop s100 .bool .eq
                (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
                  (.intLit s100 Ty.usize 0))
                (.intLit s100 Ty.u8 45)))) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [decide_eq_false hb] using hcond
      have helse : runTask p o 124
          (.expr st (.local s100 0 dwSliceTy)) =
          .ev (.ok (stdMemSliceArg n) st) := hlocal0 123
      have hdesc : stdMemBodyDesc pbytes n =
          ⟨0, 0, n, Zjson.Core.AccessMode.readOnly⟩ := by
        simp [stdMemBodyDesc, hn, hb]
      have hif := runTask_expr_ifE_false p o 124 st s100 dwSliceTy
        (.binop s100 .bool .and
          (.binop s100 .bool .gt
            (.len s100 (.local s100 0 dwSliceTy))
            (.intLit s100 Ty.usize 0))
          (.binop s100 .bool .eq
            (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
              (.intLit s100 Ty.usize 0))
            (.intLit s100 Ty.u8 45)))
        (.builtin s100 dwSliceTy .sliceToEnd
          [.local s100 0 dwSliceTy, .intLit s100 Ty.usize 1])
        (.local s100 0 dwSliceTy)
        st st (stdMemSliceArg n) hcondF helse
      simpa [hdesc, stdMemSliceArg] using hif
  · have hn0 : n = 0 := by omega
    have hleftFalse : runTask p o 123
        (.expr st
          (.binop s100 .bool .gt
            (.len s100 (.local s100 0 dwSliceTy))
            (.intLit s100 Ty.usize 0))) =
        .ev (.ok (.scalar (.bool false)) st) := by
      have hd : decide (0 < n) = false := decide_eq_false hn
      simpa [hd] using hleft
    have hcondF : runTask p o 124
        (.expr st
          (.binop s100 .bool .and
            (.binop s100 .bool .gt
              (.len s100 (.local s100 0 dwSliceTy))
              (.intLit s100 Ty.usize 0))
            (.binop s100 .bool .eq
              (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
                (.intLit s100 Ty.usize 0))
              (.intLit s100 Ty.u8 45)))) =
        .ev (.ok (.scalar (.bool false)) st) :=
      runTask_binop_and_false p o 123 st st s100 .bool
        (.binop s100 .bool .gt
          (.len s100 (.local s100 0 dwSliceTy))
          (.intLit s100 Ty.usize 0))
        (.binop s100 .bool .eq
          (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
            (.intLit s100 Ty.usize 0))
          (.intLit s100 Ty.u8 45))
        hleftFalse
    have helse : runTask p o 124
        (.expr st (.local s100 0 dwSliceTy)) =
        .ev (.ok (stdMemSliceArg n) st) := hlocal0 123
    have hdesc : stdMemBodyDesc pbytes n =
        ⟨0, 0, n, Zjson.Core.AccessMode.readOnly⟩ := by
      simp [stdMemBodyDesc, hn0]
    have hif := runTask_expr_ifE_false p o 124 st s100 dwSliceTy
      (.binop s100 .bool .and
        (.binop s100 .bool .gt
          (.len s100 (.local s100 0 dwSliceTy))
          (.intLit s100 Ty.usize 0))
        (.binop s100 .bool .eq
          (.index s100 Ty.u8 (.local s100 0 dwSliceTy)
            (.intLit s100 Ty.usize 0))
          (.intLit s100 Ty.u8 45)))
      (.builtin s100 dwSliceTy .sliceToEnd
        [.local s100 0 dwSliceTy, .intLit s100 Ty.usize 1])
      (.local s100 0 dwSliceTy)
      st st (stdMemSliceArg n) hcondF helse
    simpa [hdesc, stdMemSliceArg] using hif

/-! ## Final length/order comparison statement -/

private def stdMemCompare (limit body : List UInt8) : Bool :=
  if body.length = limit.length then
    Zjson.Theory.ZigSubset.Encoder.byteLe body limit
  else
    decide (body.length < limit.length)

private theorem stdMemCompare_stripMinus (limit text : List UInt8) :
    stdMemCompare limit (Zjson.Theory.ZigSubset.Encoder.stripMinus text) =
      Zjson.Theory.ZigSubset.Encoder.decimalWithinText limit text := by
  unfold stdMemCompare Zjson.Theory.ZigSubset.Encoder.decimalWithinText
  rfl

private theorem stdMem_tail_eval
    (p : Program) (o : ExternOracle) (st : State)
    (bid lid : LocalId)
    (dB dL : SliceDesc) (B L : List UInt8)
    (hlookB : st.env.lookup bid = some ⟨bid, .slice dB Ty.u8, .const⟩)
    (hlookL : st.env.lookup lid = some ⟨lid, .slice dL Ty.u8, .const⟩)
    (hbytesB : sliceBytes? dB st.heap = .ok B)
    (hbytesL : sliceBytes? dL st.heap = .ok L)
    (hlenB : dB.length = B.length)
    (hlenL : dL.length = L.length) :
    runTask p o 124
      (.stmt st
        (.seq s100
          (.ite s100
            (.binop s100 .bool .ne
              (.len s100 (.local s100 bid dwSliceTy))
              (.len s100 (.local s100 lid dwSliceTy)))
            (.ret s100
              (.binop s100 .bool .lt
                (.len s100 (.local s100 bid dwSliceTy))
                (.len s100 (.local s100 lid dwSliceTy))))
            (.skip s100))
          (.ret s100
            (.binop s100 .bool .ne
              (.builtin s100 Ty.u8 .memOrder
                [.local s100 bid dwSliceTy, .local s100 lid dwSliceTy])
              (.intLit s100 Ty.u8 2))))) =
      .ex (.returned (.scalar (.bool (stdMemCompare L B))) st) := by
  have hlocal1 : ∀ f : Nat,
      runTask p o (f + 1) (.expr st (.local s100 bid dwSliceTy)) =
        .ev (.ok (.slice dB Ty.u8) st) := by
    intro f
    exact runTask_expr_local p o f st s100 bid dwSliceTy
      ⟨bid, .slice dB Ty.u8, .const⟩ hlookB
  have hlocal2 : ∀ f : Nat,
      runTask p o (f + 1) (.expr st (.local s100 lid dwSliceTy)) =
        .ev (.ok (.slice dL Ty.u8) st) := by
    intro f
    exact runTask_expr_local p o f st s100 lid dwSliceTy
      ⟨lid, .slice dL Ty.u8, .const⟩ hlookL
  have hlen1 : ∀ f : Nat,
      runTask p o (f + 2)
        (.expr st (.len s100 (.local s100 bid dwSliceTy))) =
        .ev (.ok (.scalar (.int false 64 dB.length)) st) := by
    intro f
    have hloc := hlocal1 f
    have h := stdMem_runTask_expr_len p o (f + 1) st s100
      (.local s100 bid dwSliceTy) dB Ty.u8 1 st hloc
      (by decide) (by decide)
    simpa using h
  have hlen2 : ∀ f : Nat,
      runTask p o (f + 2)
        (.expr st (.len s100 (.local s100 lid dwSliceTy))) =
        .ev (.ok (.scalar (.int false 64 dL.length)) st) := by
    intro f
    have hloc := hlocal2 f
    have h := stdMem_runTask_expr_len p o (f + 1) st s100
      (.local s100 lid dwSliceTy) dL Ty.u8 1 st hloc
      (by decide) (by decide)
    simpa using h
  have hcond : runTask p o 122
      (.expr st
        (.binop s100 .bool .ne
          (.len s100 (.local s100 bid dwSliceTy))
          (.len s100 (.local s100 lid dwSliceTy)))) =
      .ev (.ok (.scalar (.bool (decide (dB.length ≠ dL.length)))) st) :=
    runTask_expr_binop p o 121 st s100 .bool .ne
      (.len s100 (.local s100 bid dwSliceTy))
      (.len s100 (.local s100 lid dwSliceTy))
      (.scalar (.int false 64 dB.length))
      (.scalar (.int false 64 dL.length))
      (.scalar (.bool (decide (dB.length ≠ dL.length))))
      (hlen1 119) (hlen2 119)
      (stdMem_evalBin_ne_u 64 dB.length dL.length)
  have hretLt : runTask p o 121
      (.expr st
        (.binop s100 .bool .lt
          (.len s100 (.local s100 bid dwSliceTy))
          (.len s100 (.local s100 lid dwSliceTy)))) =
      .ev (.ok (.scalar (.bool (decide (dB.length < dL.length)))) st) :=
    runTask_expr_binop p o 120 st s100 .bool .lt
      (.len s100 (.local s100 bid dwSliceTy))
      (.len s100 (.local s100 lid dwSliceTy))
      (.scalar (.int false 64 dB.length))
      (.scalar (.int false 64 dL.length))
      (.scalar (.bool (decide (dB.length < dL.length))))
      (hlen1 118) (hlen2 118)
      (stdMem_evalBin_lt_u 64 dB.length dL.length)
  have hmem : runTask p o 121
      (.expr st
        (.builtin s100 Ty.u8 .memOrder
          [.local s100 bid dwSliceTy, .local s100 lid dwSliceTy])) =
      .ev (.ok (.scalar (.int false 8
        (Zjson.Theory.ZigSubset.byteOrderCode B L))) st) :=
    stdMem_runTask_expr_memOrder p o 120 st st st s100 Ty.u8
      (.local s100 bid dwSliceTy) (.local s100 lid dwSliceTy)
      dB dL Ty.u8 Ty.u8
      (hlocal1 119) (hlocal2 119) rfl rfl B L hbytesB hbytesL
  have hint2 : runTask p o 121
      (.expr st (.intLit s100 Ty.u8 2)) =
      .ev (.ok (.scalar (.int false 8 2)) st) :=
    runTask_expr_intLit p o 120 st s100 Ty.u8 2
      (.scalar (.int false 8 2)) stdMem_ofIntAt_u8_2
  have hretOrder : runTask p o 122
      (.expr st
        (.binop s100 .bool .ne
          (.builtin s100 Ty.u8 .memOrder
            [.local s100 bid dwSliceTy, .local s100 lid dwSliceTy])
          (.intLit s100 Ty.u8 2))) =
      .ev (.ok (.scalar (.bool
        (decide (Zjson.Theory.ZigSubset.byteOrderCode B L ≠ 2)))) st) :=
    runTask_expr_binop p o 121 st s100 .bool .ne
      (.builtin s100 Ty.u8 .memOrder
        [.local s100 bid dwSliceTy, .local s100 lid dwSliceTy])
      (.intLit s100 Ty.u8 2)
      (.scalar (.int false 8 (Zjson.Theory.ZigSubset.byteOrderCode B L)))
      (.scalar (.int false 8 2))
      (.scalar (.bool
        (decide (Zjson.Theory.ZigSubset.byteOrderCode B L ≠ 2))))
      hmem hint2
      (stdMem_evalBin_ne_u 8 (Zjson.Theory.ZigSubset.byteOrderCode B L) 2)
  by_cases hEq : B.length = L.length
  · have hdEq : dB.length = dL.length := by
      rw [hlenB, hlenL, hEq]
    have hcondF : runTask p o 122
        (.expr st
          (.binop s100 .bool .ne
            (.len s100 (.local s100 bid dwSliceTy))
            (.len s100 (.local s100 lid dwSliceTy)))) =
        .ev (.ok (.scalar (.bool false)) st) := by
      simpa [hdEq] using hcond
    have hskip : runTask p o 122 (.stmt st (.skip s100)) =
        .ex (.normal st) :=
      stdMem_runTask_stmt_skip p o 121 st s100
    have hite : runTask p o 123
        (.stmt st
          (.ite s100
            (.binop s100 .bool .ne
              (.len s100 (.local s100 bid dwSliceTy))
              (.len s100 (.local s100 lid dwSliceTy)))
            (.ret s100
              (.binop s100 .bool .lt
                (.len s100 (.local s100 bid dwSliceTy))
                (.len s100 (.local s100 lid dwSliceTy))))
            (.skip s100))) =
        .ex (.normal st) :=
      stdMem_runTask_stmt_ite_false p o 122 st s100
        (.binop s100 .bool .ne
          (.len s100 (.local s100 bid dwSliceTy))
          (.len s100 (.local s100 lid dwSliceTy)))
        (.ret s100
          (.binop s100 .bool .lt
            (.len s100 (.local s100 bid dwSliceTy))
            (.len s100 (.local s100 lid dwSliceTy))))
        (.skip s100) (.ex (.normal st)) hcondF hskip
    have hret2 : runTask p o 123
        (.stmt st
          (.ret s100
            (.binop s100 .bool .ne
              (.builtin s100 Ty.u8 .memOrder
                [.local s100 bid dwSliceTy, .local s100 lid dwSliceTy])
              (.intLit s100 Ty.u8 2)))) =
        .ex (.returned (.scalar (.bool (stdMemCompare L B))) st) := by
      have hstep := runTask_stmt_ret p o 122 st s100
        (.binop s100 .bool .ne
          (.builtin s100 Ty.u8 .memOrder
            [.local s100 bid dwSliceTy, .local s100 lid dwSliceTy])
          (.intLit s100 Ty.u8 2))
        (.scalar (.bool (decide (Zjson.Theory.ZigSubset.byteOrderCode B L ≠ 2))))
        st hretOrder
      have hval : decide (Zjson.Theory.ZigSubset.byteOrderCode B L ≠ 2) =
          stdMemCompare L B := by
        have hbne := stdMem_nat_ne_eq_decide
          (Zjson.Theory.ZigSubset.byteOrderCode B L) 2
        have hle := byteOrderCode_byteLe B L
        rw [stdMemCompare, if_pos hEq]
        rw [← hbne, hle]
      rw [hval] at hstep
      exact hstep
    exact stdMem_runTask_stmt_seq p o 123 st s100 _ _ st
      (.ex (.returned (.scalar (.bool (stdMemCompare L B))) st))
      hite hret2
  · have hdNe : dB.length ≠ dL.length := by
      intro h
      apply hEq
      rw [← hlenB, ← hlenL]
      exact h
    have hcondT : runTask p o 122
        (.expr st
          (.binop s100 .bool .ne
            (.len s100 (.local s100 bid dwSliceTy))
            (.len s100 (.local s100 lid dwSliceTy)))) =
        .ev (.ok (.scalar (.bool true)) st) := by
      simpa [hdNe] using hcond
    have hret1 : runTask p o 122
        (.stmt st
          (.ret s100
            (.binop s100 .bool .lt
              (.len s100 (.local s100 bid dwSliceTy))
              (.len s100 (.local s100 lid dwSliceTy))))) =
        .ex (.returned (.scalar (.bool (stdMemCompare L B))) st) := by
      have hstep := runTask_stmt_ret p o 121 st s100
        (.binop s100 .bool .lt
          (.len s100 (.local s100 bid dwSliceTy))
          (.len s100 (.local s100 lid dwSliceTy)))
        (.scalar (.bool (decide (dB.length < dL.length)))) st hretLt
      have hval : decide (dB.length < dL.length) = stdMemCompare L B := by
        rw [stdMemCompare, if_neg hEq, hlenB, hlenL]
      rw [hval] at hstep
      exact hstep
    have hite : runTask p o 123
        (.stmt st
          (.ite s100
            (.binop s100 .bool .ne
              (.len s100 (.local s100 bid dwSliceTy))
              (.len s100 (.local s100 lid dwSliceTy)))
            (.ret s100
              (.binop s100 .bool .lt
                (.len s100 (.local s100 bid dwSliceTy))
                (.len s100 (.local s100 lid dwSliceTy))))
            (.skip s100))) =
        .ex (.returned (.scalar (.bool (stdMemCompare L B))) st) :=
      stdMem_runTask_stmt_ite_true p o 122 st s100
        (.binop s100 .bool .ne
          (.len s100 (.local s100 bid dwSliceTy))
          (.len s100 (.local s100 lid dwSliceTy)))
        (.ret s100
          (.binop s100 .bool .lt
            (.len s100 (.local s100 bid dwSliceTy))
            (.len s100 (.local s100 lid dwSliceTy))))
        (.skip s100)
        (.ex (.returned (.scalar (.bool (stdMemCompare L B))) st))
        hcondT hret1
    exact stdMem_runTask_stmt_seq_returned p o 123 st s100 _ _
      (.scalar (.bool (stdMemCompare L B))) st hite

/-! ## Well-formedness and denotations -/

theorem decimalWithin53_program_wf : decimalWithin53Program.wf = true := by
  decide

theorem decimalWithin53_program_denotation
    (pbytes : Nat → UInt8) (n : Nat) :
    ∃ st : State,
      call decimalWithin53Program ExternOracle.never 128 0
        [stdMemSliceArg n]
        (stdMemInputState pbytes n) =
        .ok (.scalar (.bool
          (Encoder.decimalWithin53Text ((List.range n).map pbytes)))) st ∧
      st = stdMem53EndState pbytes n := by
  let p := decimalWithin53Program
  let o := ExternOracle.never
  let f := decimalWithin53Func
  let st0 : State := stdMemInputState pbytes n
  let arg : Val := stdMemSliceArg n
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params [arg], defers := [] }
  let bodySlice : Val := .slice (stdMemBodyDesc pbytes n) Ty.u8
  let stExt1 : State :=
    { stEntry with env := ⟨1, bodySlice, .const⟩ :: stEntry.env }
  let limStr : String := "9007199254740991"
  let limDesc : SliceDesc :=
    ⟨1, 0, (stringLitBytes limStr).length, Zjson.Core.AccessMode.readOnly⟩
  let limVal : Val := .slice limDesc Ty.u8
  let stH : State :=
    { stExt1 with
        heap := stExt1.heap.setAlloc 1 (stringLitAlloc limStr),
        nextAlloc := 2 }
  let stLimit : State :=
    { stH with env := ⟨2, limVal, .const⟩ :: stH.env }
  let B : List UInt8 :=
    Zjson.Theory.ZigSubset.Encoder.stripMinus ((List.range n).map pbytes)
  let L : List UInt8 := Zjson.Theory.ZigSubset.Encoder.limit53
  let result : Val :=
    .scalar (.bool (stdMemCompare L B))
  have hlook0Entry : stEntry.env.lookup 0 =
      some ⟨0, arg, .const⟩ := by
    simp [stEntry, f, decimalWithin53Func, Env.ofParams, Env.lookup, arg]
  have hheap0Entry : stEntry.heap.lookup 0 =
      some (stdMemInputAlloc pbytes n) := by
    simp [stEntry, st0, stdMemInputState, initialState, Heap.lookup,
      Heap.setAlloc]
  have hnextEntry : stEntry.nextAlloc = 1 := by
    simp [stEntry, st0, stdMemInputState, initialState]
  have hnextExt1 : stExt1.nextAlloc = 1 := by
    simpa [stExt1] using hnextEntry
  have hinitBody : runTask p o 125 (.expr stEntry stdMemBodyExpr) =
      .ev (.ok bodySlice stEntry) := by
    have h := stdMemBodyExpr_eval p o pbytes n stEntry hlook0Entry hheap0Entry
    simpa [bodySlice] using h
  have hstrLit : runTask p o 124
      (.expr stExt1 (.strLit s100 limStr)) =
      .ev (.ok limVal stH) := by
    have h := stdMem_runTask_expr_strLit p o 123 stExt1 s100 limStr
    have hlim : limVal =
        .slice ⟨stExt1.nextAlloc, 0, (stringLitBytes limStr).length,
          Zjson.Core.AccessMode.readOnly⟩ Ty.u8 := by
      simp [limVal, limDesc, hnextExt1]
    have hstH : stH =
        { stExt1 with
            heap := stExt1.heap.setAlloc stExt1.nextAlloc (stringLitAlloc limStr),
            nextAlloc := stExt1.nextAlloc + 1 } := by
      simp [stH, hnextExt1]
    rw [hlim, hstH]
    exact h
  have hlook2Limit : stLimit.env.lookup 2 =
      some ⟨2, limVal, .const⟩ := by
    simp [stLimit, Env.lookup]
  have hlook1Limit : stLimit.env.lookup 1 =
      some ⟨1, bodySlice, .const⟩ := by
    simp [stLimit, stH, stExt1, Env.lookup]
  have hlook2Limit' : stLimit.env.lookup 2 =
      some ⟨2, .slice limDesc Ty.u8, .const⟩ := by
    simpa [limVal] using hlook2Limit
  have hlook1Limit' : stLimit.env.lookup 1 =
      some ⟨1, .slice (stdMemBodyDesc pbytes n) Ty.u8, .const⟩ := by
    simpa [bodySlice] using hlook1Limit
  have hheap0Limit : stLimit.heap.lookup 0 =
      some (stdMemInputAlloc pbytes n) := by
    have : stLimit.heap = (Heap.empty.setAlloc 0 (stdMemInputAlloc pbytes n)).setAlloc 1 (stringLitAlloc limStr) := by
      simp [stLimit, stH, stExt1, stEntry, st0, stdMemInputState, initialState,
        Heap.setAlloc]
    rw [this]
    simp [Heap.lookup, Heap.setAlloc]
  have hheap1Limit : stLimit.heap.lookup 1 =
      some (stringLitAlloc limStr) := by
    have : stLimit.heap = (Heap.empty.setAlloc 0 (stdMemInputAlloc pbytes n)).setAlloc 1 (stringLitAlloc limStr) := by
      simp [stLimit, stH, stExt1, stEntry, st0, stdMemInputState, initialState,
        Heap.setAlloc]
    rw [this]
    simp [Heap.lookup, Heap.setAlloc]
  have hbytesB : sliceBytes? (stdMemBodyDesc pbytes n) stLimit.heap =
      .ok B := by
    simpa [B] using stdMem_sliceBytes_bodyDesc stLimit.heap pbytes n hheap0Limit
  have hbytesL : sliceBytes? limDesc stLimit.heap = .ok L := by
    have h := stdMem_sliceBytes_stringLit stLimit.heap 1 limStr hheap1Limit
    have hlim : limDesc =
        ⟨1, 0, (stringLitBytes limStr).length,
          Zjson.Core.AccessMode.readOnly⟩ := rfl
    rw [hlim, h]
    simp [L, limStr, stdMem_stringLitBytes_limit53]
  have hlenB : (stdMemBodyDesc pbytes n).length = B.length := by
    simp [B, stdMem_bodyDesc_length]
  have hlenL : limDesc.length = L.length := by
    simp [limDesc, L, limStr, stdMem_stringLitBytes_limit53]
  have htail : runTask p o 124
      (.stmt stLimit
        (.seq s100
          (.ite s100
            (.binop s100 .bool .ne
              (.len s100 (.local s100 1 dwSliceTy))
              (.len s100 (.local s100 2 dwSliceTy)))
            (.ret s100
              (.binop s100 .bool .lt
                (.len s100 (.local s100 1 dwSliceTy))
                (.len s100 (.local s100 2 dwSliceTy))))
            (.skip s100))
          (.ret s100
            (.binop s100 .bool .ne
              (.builtin s100 Ty.u8 .memOrder
                [.local s100 1 dwSliceTy,
                  .local s100 2 dwSliceTy])
              (.intLit s100 Ty.u8 2))))) =
      .ex (.returned result stLimit) := by
    have h := stdMem_tail_eval p o stLimit 1 2
      (stdMemBodyDesc pbytes n) limDesc B L
      hlook1Limit' hlook2Limit' hbytesB hbytesL hlenB hlenL
    simpa [result] using h
  -- second declaration
  have hdecl2 : runTask p o 125
      (.stmt stExt1
        (.decl s100 .const 2 dwSliceTy
          (.strLit s100 limStr)
          (.seq s100
            (.ite s100
              (.binop s100 .bool .ne
                (.len s100 (.local s100 1 dwSliceTy))
                (.len s100 (.local s100 2 dwSliceTy)))
              (.ret s100
                (.binop s100 .bool .lt
                  (.len s100 (.local s100 1 dwSliceTy))
                  (.len s100 (.local s100 2 dwSliceTy))))
              (.skip s100))
            (.ret s100
              (.binop s100 .bool .ne
                (.builtin s100 Ty.u8 .memOrder
                  [.local s100 1 dwSliceTy,
                    .local s100 2 dwSliceTy])
                (.intLit s100 Ty.u8 2)))))) =
      .ex (.returned result stLimit) := by
    have hb := stdMem_runTask_stmt_decl p o 124 stExt1 s100 .const 2 dwSliceTy
      (.strLit s100 limStr)
      (.seq s100
        (.ite s100
          (.binop s100 .bool .ne
            (.len s100 (.local s100 1 dwSliceTy))
            (.len s100 (.local s100 2 dwSliceTy)))
          (.ret s100
            (.binop s100 .bool .lt
              (.len s100 (.local s100 1 dwSliceTy))
              (.len s100 (.local s100 2 dwSliceTy))))
          (.skip s100))
        (.ret s100
          (.binop s100 .bool .ne
            (.builtin s100 Ty.u8 .memOrder
              [.local s100 1 dwSliceTy,
                .local s100 2 dwSliceTy])
            (.intLit s100 Ty.u8 2))))
      limVal stH (.ex (.returned result stLimit)) hstrLit
      (by simpa [stLimit] using htail)
    exact hb
  -- first declaration
  have hdecl1 : runTask p o 126
      (.stmt stEntry
        (.decl s100 .const 1 dwSliceTy stdMemBodyExpr
          (.decl s100 .const 2 dwSliceTy
            (.strLit s100 limStr)
            (.seq s100
              (.ite s100
                (.binop s100 .bool .ne
                  (.len s100 (.local s100 1 dwSliceTy))
                  (.len s100 (.local s100 2 dwSliceTy)))
                (.ret s100
                  (.binop s100 .bool .lt
                    (.len s100 (.local s100 1 dwSliceTy))
                    (.len s100 (.local s100 2 dwSliceTy))))
                (.skip s100))
              (.ret s100
                (.binop s100 .bool .ne
                  (.builtin s100 Ty.u8 .memOrder
                    [.local s100 1 dwSliceTy,
                      .local s100 2 dwSliceTy])
                  (.intLit s100 Ty.u8 2))))))) =
      .ex (.returned result stLimit) :=
    stdMem_runTask_stmt_decl p o 125 stEntry s100 .const 1 dwSliceTy
      stdMemBodyExpr
      (.decl s100 .const 2 dwSliceTy
        (.strLit s100 limStr)
        (.seq s100
          (.ite s100
            (.binop s100 .bool .ne
              (.len s100 (.local s100 1 dwSliceTy))
              (.len s100 (.local s100 2 dwSliceTy)))
            (.ret s100
              (.binop s100 .bool .lt
                (.len s100 (.local s100 1 dwSliceTy))
                (.len s100 (.local s100 2 dwSliceTy))))
            (.skip s100))
          (.ret s100
            (.binop s100 .bool .ne
              (.builtin s100 Ty.u8 .memOrder
                [.local s100 1 dwSliceTy,
                  .local s100 2 dwSliceTy])
              (.intLit s100 Ty.u8 2)))))
      bodySlice stEntry (.ex (.returned result stLimit)) hinitBody hdecl2
  have hbodyF : f.body =
      .decl s100 .const 1 dwSliceTy stdMemBodyExpr
        (.decl s100 .const 2 dwSliceTy
          (.strLit s100 limStr)
          (.seq s100
            (.ite s100
              (.binop s100 .bool .ne
                (.len s100 (.local s100 1 dwSliceTy))
                (.len s100 (.local s100 2 dwSliceTy)))
              (.ret s100
                (.binop s100 .bool .lt
                  (.len s100 (.local s100 1 dwSliceTy))
                  (.len s100 (.local s100 2 dwSliceTy))))
              (.skip s100))
            (.ret s100
              (.binop s100 .bool .ne
                (.builtin s100 Ty.u8 .memOrder
                  [.local s100 1 dwSliceTy,
                    .local s100 2 dwSliceTy])
                (.intLit s100 Ty.u8 2))))) := rfl
  have hblock : runTask p o 127
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned result stLimit) := by
    have hb : runTask p o 126
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned result stLimit) := by
      have hdef : { stEntry with defers := [] } = stEntry := by simp [stEntry]
      rw [hdef, hbodyF]
      exact hdecl1
    have hblk := runTask_stmt_block_returned p o 125 stEntry f.span f.body
      result stLimit hb (by simp [stLimit, stH, stExt1, stEntry])
    simpa using hblk
  have hfunc : p.func? 0 = some f := by
    simp [p, decimalWithin53Program, f, decimalWithin53Func, Program.func?]
  have hlen : ([arg] : List Val).length = f.params.length := rfl
  have hty : result.hasTy f.ret = true := by
    simp [result, f, decimalWithin53Func, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallTask := runTask_call_returned p o 127 0 [arg] st0 f result
    stLimit hfunc hlen (by simpa [stEntry] using hblock) hty
  have hcall' : call p o 128 0 [arg] st0 =
      .ok result (stdMem53EndState pbytes n) := by
    change (runTask p o 128 (.call 0 [arg] st0)).asRun =
      .ok result (stdMem53EndState pbytes n)
    rw [hcallTask]
    have hstate :
        { stLimit with env := st0.env, defers := st0.defers } =
          stdMem53EndState pbytes n := by
      simp [stLimit, stH, stExt1, stEntry, st0, stdMem53EndState,
        stdMemInputState, initialState, Heap.setAlloc, limStr]
    rw [hstate]
    rfl
  have hresVal : result =
      .scalar (.bool
        (Encoder.decimalWithin53Text ((List.range n).map pbytes))) := by
    have hcmp : stdMemCompare L B =
        Encoder.decimalWithin53Text ((List.range n).map pbytes) := by
      have h := stdMemCompare_stripMinus
        (Zjson.Theory.ZigSubset.Encoder.limit53) ((List.range n).map pbytes)
      simpa [L, B, Encoder.decimalWithin53Text] using h
    simp [result, hcmp]
  refine ⟨stdMem53EndState pbytes n, ?_, rfl⟩
  simpa [hresVal] using hcall'

theorem decimalWithin64_program_wf : decimalWithin64Program.wf = true := by
  decide

theorem decimalWithin64_program_denotation
    (pbytes : Nat → UInt8) (n : Nat) (negative : Bool) :
    ∃ st : State,
      call decimalWithin64Program ExternOracle.never 128 0
        [stdMemSliceArg n, .scalar (.bool negative)]
        (stdMemInputState pbytes n) =
        .ok (.scalar (.bool
          (Encoder.decimalWithin64Text ((List.range n).map pbytes) negative))) st ∧
      st = stdMem64EndState pbytes n negative := by
  let p := decimalWithin64Program
  let o := ExternOracle.never
  let f := decimalWithin64Func
  let st0 : State := stdMemInputState pbytes n
  let arg : Val := stdMemSliceArg n
  let negVal : Val := .scalar (.bool negative)
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params [arg, negVal], defers := [] }
  let bodySlice : Val := .slice (stdMemBodyDesc pbytes n) Ty.u8
  let stExt1 : State :=
    { stEntry with env := ⟨2, bodySlice, .const⟩ :: stEntry.env }
  let limStr : String := stdMem64LimitString negative
  let limDesc : SliceDesc :=
    ⟨1, 0, (stringLitBytes limStr).length, Zjson.Core.AccessMode.readOnly⟩
  let limVal : Val := .slice limDesc Ty.u8
  let stH : State :=
    { stExt1 with
        heap := stExt1.heap.setAlloc 1 (stringLitAlloc limStr),
        nextAlloc := 2 }
  let stLimit : State :=
    { stH with env := ⟨3, limVal, .const⟩ :: stH.env }
  let B : List UInt8 :=
    Zjson.Theory.ZigSubset.Encoder.stripMinus ((List.range n).map pbytes)
  let L : List UInt8 :=
    if negative then Zjson.Theory.ZigSubset.Encoder.limit64Neg
    else Zjson.Theory.ZigSubset.Encoder.limit64Pos
  let result : Val :=
    .scalar (.bool (stdMemCompare L B))
  have hlook0Entry : stEntry.env.lookup 0 =
      some ⟨0, arg, .const⟩ := by
    simp [stEntry, f, decimalWithin64Func, Env.ofParams, Env.lookup, arg, negVal]
  have hlook1Entry : stEntry.env.lookup 1 =
      some ⟨1, negVal, .const⟩ := by
    simp [stEntry, f, decimalWithin64Func, Env.ofParams, Env.lookup, arg, negVal]
  have hheap0Entry : stEntry.heap.lookup 0 =
      some (stdMemInputAlloc pbytes n) := by
    simp [stEntry, st0, stdMemInputState, initialState, Heap.lookup,
      Heap.setAlloc]
  have hnextEntry : stEntry.nextAlloc = 1 := by
    simp [stEntry, st0, stdMemInputState, initialState]
  have hnextExt1 : stExt1.nextAlloc = 1 := by
    simpa [stExt1] using hnextEntry
  have hlook1Ext1 : stExt1.env.lookup 1 =
      some ⟨1, negVal, .const⟩ := by
    simp [stExt1, Env.lookup, hlook1Entry]
  have hinitBody : runTask p o 125 (.expr stEntry stdMemBodyExpr) =
      .ev (.ok bodySlice stEntry) := by
    have h := stdMemBodyExpr_eval p o pbytes n stEntry hlook0Entry hheap0Entry
    simpa [bodySlice] using h
  have hnegLocal : runTask p o 123
      (.expr stExt1 (.local s100 1 .bool)) =
      .ev (.ok negVal stExt1) := by
    exact runTask_expr_local p o 122 stExt1 s100 1 .bool
      ⟨1, negVal, .const⟩ hlook1Ext1
  have hlimIf : runTask p o 124
      (.expr stExt1
        (.ifE s100 dwSliceTy
          (.local s100 1 .bool)
          (.strLit s100 "9223372036854775808")
          (.strLit s100 "18446744073709551615"))) =
      .ev (.ok limVal stH) := by
    cases negative with
    | true =>
        have hcond : runTask p o 123
            (.expr stExt1 (.local s100 1 .bool)) =
            .ev (.ok (.scalar (.bool true)) stExt1) := by
          simpa [negVal] using hnegLocal
        have hstr := stdMem_runTask_expr_strLit p o 122 stExt1 s100
          "9223372036854775808"
        have hbranch : runTask p o 123
            (.expr stExt1 (.strLit s100 "9223372036854775808")) =
            .ev (.ok limVal stH) := by
          have hlimval : limVal =
              .slice ⟨stExt1.nextAlloc, 0,
                (stringLitBytes "9223372036854775808").length,
                Zjson.Core.AccessMode.readOnly⟩ Ty.u8 := by
            simp [limVal, limDesc, limStr, stdMem64LimitString, hnextExt1]
          have hstH' : stH =
              { stExt1 with
                  heap := stExt1.heap.setAlloc stExt1.nextAlloc
                    (stringLitAlloc "9223372036854775808"),
                  nextAlloc := stExt1.nextAlloc + 1 } := by
            simp [stH, limStr, stdMem64LimitString, hnextExt1]
          rw [hlimval, hstH']
          exact hstr
        exact runTask_expr_ifE_true p o 123 stExt1 s100 dwSliceTy
          (.local s100 1 .bool)
          (.strLit s100 "9223372036854775808")
          (.strLit s100 "18446744073709551615")
          stExt1 stH limVal hcond hbranch
    | false =>
        have hcond : runTask p o 123
            (.expr stExt1 (.local s100 1 .bool)) =
            .ev (.ok (.scalar (.bool false)) stExt1) := by
          simpa [negVal] using hnegLocal
        have hstr := stdMem_runTask_expr_strLit p o 122 stExt1 s100
          "18446744073709551615"
        have hbranch : runTask p o 123
            (.expr stExt1 (.strLit s100 "18446744073709551615")) =
            .ev (.ok limVal stH) := by
          have hlimval : limVal =
              .slice ⟨stExt1.nextAlloc, 0,
                (stringLitBytes "18446744073709551615").length,
                Zjson.Core.AccessMode.readOnly⟩ Ty.u8 := by
            simp [limVal, limDesc, limStr, stdMem64LimitString, hnextExt1]
          have hstH' : stH =
              { stExt1 with
                  heap := stExt1.heap.setAlloc stExt1.nextAlloc
                    (stringLitAlloc "18446744073709551615"),
                  nextAlloc := stExt1.nextAlloc + 1 } := by
            simp [stH, limStr, stdMem64LimitString, hnextExt1]
          rw [hlimval, hstH']
          exact hstr
        exact runTask_expr_ifE_false p o 123 stExt1 s100 dwSliceTy
          (.local s100 1 .bool)
          (.strLit s100 "9223372036854775808")
          (.strLit s100 "18446744073709551615")
          stExt1 stH limVal hcond hbranch
  have hlook2Limit : stLimit.env.lookup 2 =
      some ⟨2, .slice (stdMemBodyDesc pbytes n) Ty.u8, .const⟩ := by
    simp [stLimit, stH, stExt1, bodySlice, Env.lookup]
  have hlook3Limit : stLimit.env.lookup 3 =
      some ⟨3, .slice limDesc Ty.u8, .const⟩ := by
    simp [stLimit, limVal, Env.lookup]
  have hheap0Limit : stLimit.heap.lookup 0 =
      some (stdMemInputAlloc pbytes n) := by
    have hheap : stLimit.heap =
        (Heap.empty.setAlloc 0 (stdMemInputAlloc pbytes n)).setAlloc 1
          (stringLitAlloc limStr) := by
      simp [stLimit, stH, stExt1, stEntry, st0, stdMemInputState,
        initialState, Heap.setAlloc]
    rw [hheap]
    simp [Heap.lookup, Heap.setAlloc]
  have hheap1Limit : stLimit.heap.lookup 1 =
      some (stringLitAlloc limStr) := by
    have hheap : stLimit.heap =
        (Heap.empty.setAlloc 0 (stdMemInputAlloc pbytes n)).setAlloc 1
          (stringLitAlloc limStr) := by
      simp [stLimit, stH, stExt1, stEntry, st0, stdMemInputState,
        initialState, Heap.setAlloc]
    rw [hheap]
    simp [Heap.lookup, Heap.setAlloc]
  have hbytesB : sliceBytes? (stdMemBodyDesc pbytes n) stLimit.heap =
      .ok B := by
    simpa [B] using stdMem_sliceBytes_bodyDesc stLimit.heap pbytes n hheap0Limit
  have hbytesL : sliceBytes? limDesc stLimit.heap = .ok L := by
    have h := stdMem_sliceBytes_stringLit stLimit.heap 1 limStr hheap1Limit
    have hlim : limDesc =
        ⟨1, 0, (stringLitBytes limStr).length,
          Zjson.Core.AccessMode.readOnly⟩ := rfl
    rw [hlim, h]
    congr 1
    cases negative <;>
      simp [L, limStr, stdMem64LimitString,
        stdMem_stringLitBytes_limit64Neg, stdMem_stringLitBytes_limit64Pos]
  have hlenB : (stdMemBodyDesc pbytes n).length = B.length := by
    simp [B, stdMem_bodyDesc_length]
  have hlenL : limDesc.length = L.length := by
    cases negative <;>
      simp [limDesc, L, limStr, stdMem64LimitString,
        stdMem_stringLitBytes_limit64Neg, stdMem_stringLitBytes_limit64Pos]
  have htail : runTask p o 124
      (.stmt stLimit
        (.seq s100
          (.ite s100
            (.binop s100 .bool .ne
              (.len s100 (.local s100 2 dwSliceTy))
              (.len s100 (.local s100 3 dwSliceTy)))
            (.ret s100
              (.binop s100 .bool .lt
                (.len s100 (.local s100 2 dwSliceTy))
                (.len s100 (.local s100 3 dwSliceTy))))
            (.skip s100))
          (.ret s100
            (.binop s100 .bool .ne
              (.builtin s100 Ty.u8 .memOrder
                [.local s100 2 dwSliceTy,
                  .local s100 3 dwSliceTy])
              (.intLit s100 Ty.u8 2))))) =
      .ex (.returned result stLimit) := by
    have h := stdMem_tail_eval p o stLimit 2 3
      (stdMemBodyDesc pbytes n) limDesc B L
      hlook2Limit hlook3Limit hbytesB hbytesL hlenB hlenL
    simpa [result] using h
  have hdecl2 : runTask p o 125
      (.stmt stExt1
        (.decl s100 .const 3 dwSliceTy
          (.ifE s100 dwSliceTy
            (.local s100 1 .bool)
            (.strLit s100 "9223372036854775808")
            (.strLit s100 "18446744073709551615"))
          (.seq s100
            (.ite s100
              (.binop s100 .bool .ne
                (.len s100 (.local s100 2 dwSliceTy))
                (.len s100 (.local s100 3 dwSliceTy)))
              (.ret s100
                (.binop s100 .bool .lt
                  (.len s100 (.local s100 2 dwSliceTy))
                  (.len s100 (.local s100 3 dwSliceTy))))
              (.skip s100))
            (.ret s100
              (.binop s100 .bool .ne
                (.builtin s100 Ty.u8 .memOrder
                  [.local s100 2 dwSliceTy,
                    .local s100 3 dwSliceTy])
                (.intLit s100 Ty.u8 2)))))) =
      .ex (.returned result stLimit) := by
    have hb := stdMem_runTask_stmt_decl p o 124 stExt1 s100 .const 3 dwSliceTy
      (.ifE s100 dwSliceTy
        (.local s100 1 .bool)
        (.strLit s100 "9223372036854775808")
        (.strLit s100 "18446744073709551615"))
      (.seq s100
        (.ite s100
          (.binop s100 .bool .ne
            (.len s100 (.local s100 2 dwSliceTy))
            (.len s100 (.local s100 3 dwSliceTy)))
          (.ret s100
            (.binop s100 .bool .lt
              (.len s100 (.local s100 2 dwSliceTy))
              (.len s100 (.local s100 3 dwSliceTy))))
          (.skip s100))
        (.ret s100
          (.binop s100 .bool .ne
            (.builtin s100 Ty.u8 .memOrder
              [.local s100 2 dwSliceTy,
                .local s100 3 dwSliceTy])
            (.intLit s100 Ty.u8 2))))
      limVal stH (.ex (.returned result stLimit)) hlimIf
      (by simpa [stLimit] using htail)
    exact hb
  have hdecl1 : runTask p o 126
      (.stmt stEntry
        (.decl s100 .const 2 dwSliceTy stdMemBodyExpr
          (.decl s100 .const 3 dwSliceTy
            (.ifE s100 dwSliceTy
              (.local s100 1 .bool)
              (.strLit s100 "9223372036854775808")
              (.strLit s100 "18446744073709551615"))
            (.seq s100
              (.ite s100
                (.binop s100 .bool .ne
                  (.len s100 (.local s100 2 dwSliceTy))
                  (.len s100 (.local s100 3 dwSliceTy)))
                (.ret s100
                  (.binop s100 .bool .lt
                    (.len s100 (.local s100 2 dwSliceTy))
                    (.len s100 (.local s100 3 dwSliceTy))))
                (.skip s100))
              (.ret s100
                (.binop s100 .bool .ne
                  (.builtin s100 Ty.u8 .memOrder
                    [.local s100 2 dwSliceTy,
                      .local s100 3 dwSliceTy])
                  (.intLit s100 Ty.u8 2))))))) =
      .ex (.returned result stLimit) :=
    stdMem_runTask_stmt_decl p o 125 stEntry s100 .const 2 dwSliceTy
      stdMemBodyExpr
      (.decl s100 .const 3 dwSliceTy
        (.ifE s100 dwSliceTy
          (.local s100 1 .bool)
          (.strLit s100 "9223372036854775808")
          (.strLit s100 "18446744073709551615"))
        (.seq s100
          (.ite s100
            (.binop s100 .bool .ne
              (.len s100 (.local s100 2 dwSliceTy))
              (.len s100 (.local s100 3 dwSliceTy)))
            (.ret s100
              (.binop s100 .bool .lt
                (.len s100 (.local s100 2 dwSliceTy))
                (.len s100 (.local s100 3 dwSliceTy))))
            (.skip s100))
          (.ret s100
            (.binop s100 .bool .ne
              (.builtin s100 Ty.u8 .memOrder
                [.local s100 2 dwSliceTy,
                  .local s100 3 dwSliceTy])
              (.intLit s100 Ty.u8 2)))))
      bodySlice stEntry (.ex (.returned result stLimit)) hinitBody hdecl2
  have hbodyF : f.body =
      .decl s100 .const 2 dwSliceTy stdMemBodyExpr
        (.decl s100 .const 3 dwSliceTy
          (.ifE s100 dwSliceTy
            (.local s100 1 .bool)
            (.strLit s100 "9223372036854775808")
            (.strLit s100 "18446744073709551615"))
          (.seq s100
            (.ite s100
              (.binop s100 .bool .ne
                (.len s100 (.local s100 2 dwSliceTy))
                (.len s100 (.local s100 3 dwSliceTy)))
              (.ret s100
                (.binop s100 .bool .lt
                  (.len s100 (.local s100 2 dwSliceTy))
                  (.len s100 (.local s100 3 dwSliceTy))))
              (.skip s100))
            (.ret s100
              (.binop s100 .bool .ne
                (.builtin s100 Ty.u8 .memOrder
                  [.local s100 2 dwSliceTy,
                    .local s100 3 dwSliceTy])
                (.intLit s100 Ty.u8 2))))) := rfl
  have hblock : runTask p o 127
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned result stLimit) := by
    have hb : runTask p o 126
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned result stLimit) := by
      have hdef : { stEntry with defers := [] } = stEntry := by simp [stEntry]
      rw [hdef, hbodyF]
      exact hdecl1
    have hblk := runTask_stmt_block_returned p o 125 stEntry f.span f.body
      result stLimit hb (by simp [stLimit, stH, stExt1, stEntry])
    simpa using hblk
  have hfunc : p.func? 0 = some f := by
    simp [p, decimalWithin64Program, f, decimalWithin64Func, Program.func?]
  have hlen : ([arg, negVal] : List Val).length = f.params.length := rfl
  have hty : result.hasTy f.ret = true := by
    simp [result, f, decimalWithin64Func, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallTask := runTask_call_returned p o 127 0 [arg, negVal] st0 f result
    stLimit hfunc hlen (by simpa [stEntry] using hblock) hty
  have hcall' : call p o 128 0 [arg, negVal] st0 =
      .ok result (stdMem64EndState pbytes n negative) := by
    change (runTask p o 128 (.call 0 [arg, negVal] st0)).asRun =
      .ok result (stdMem64EndState pbytes n negative)
    rw [hcallTask]
    have hstate :
        { stLimit with env := st0.env, defers := st0.defers } =
          stdMem64EndState pbytes n negative := by
      simp [stLimit, stH, stExt1, stEntry, st0, stdMem64EndState,
        stdMemInputState, initialState, Heap.setAlloc, limStr]
    rw [hstate]
    rfl
  have hresVal : result =
      .scalar (.bool
        (Encoder.decimalWithin64Text ((List.range n).map pbytes) negative)) := by
    have hcmp : stdMemCompare L B =
        Encoder.decimalWithin64Text ((List.range n).map pbytes) negative := by
      have h := stdMemCompare_stripMinus L ((List.range n).map pbytes)
      simpa [L, B, Encoder.decimalWithin64Text] using h
    simp [result, hcmp]
  refine ⟨stdMem64EndState pbytes n negative, ?_, rfl⟩
  simpa [hresVal] using hcall'

/-! ## Non-vacuity witnesses and refinement aliases -/

theorem decimalWithin53_source_refines_intValueInRange (n : Int) :
    Encoder.decimalWithin53Text (Encoder.signedDecimalDigits n) =
      Zjson.Python.Dumps.intValueInRange n :=
  Encoder.decimalWithin53_refines_intValueInRange n

theorem decimalWithin64_source_refines_intKeyInRange (n : Int) :
    Encoder.decimalWithin64Text (Encoder.signedDecimalDigits n)
        (decide (n < 0)) = Zjson.Python.Dumps.intKeyInRange n :=
  Encoder.decimalWithin64_refines_intKeyInRange n

theorem witness_decimalWithin53_program_bounds :
    ∃ st,
      call decimalWithin53Program ExternOracle.never 128 0
        [stdMemSliceArg 16]
        (stdMemInputState (stdMemBytesOfList Encoder.limit53) 16) =
        .ok (.scalar (.bool true)) st ∧
      st = stdMem53EndState (stdMemBytesOfList Encoder.limit53) 16 := by
  have hmap : (List.range 16).map (stdMemBytesOfList Encoder.limit53) =
      Encoder.limit53 := by
    rw [← Encoder.limit53_length]
    exact stdMem_map_range_bytesOfList Encoder.limit53
  obtain ⟨st, hcall, hst⟩ :=
    decimalWithin53_program_denotation (stdMemBytesOfList Encoder.limit53) 16
  have htxt : Encoder.decimalWithin53Text
      ((List.range 16).map (stdMemBytesOfList Encoder.limit53)) = true := by
    rw [hmap]
    decide
  refine ⟨st, ?_, hst⟩
  rw [hcall, htxt]

theorem witness_decimalWithin53_program_reject :
    ∃ st,
      call decimalWithin53Program ExternOracle.never 128 0
        [stdMemSliceArg 16]
        (stdMemInputState
          (stdMemBytesOfList (Encoder.limit53.dropLast ++ [0x32])) 16) =
        .ok (.scalar (.bool false)) st := by
  have hlen : (Encoder.limit53.dropLast ++ [0x32]).length = 16 := by decide
  have hmap : (List.range 16).map
      (stdMemBytesOfList (Encoder.limit53.dropLast ++ [0x32])) =
      Encoder.limit53.dropLast ++ [0x32] := by
    rw [← hlen]
    exact stdMem_map_range_bytesOfList (Encoder.limit53.dropLast ++ [0x32])
  obtain ⟨st, hcall, _⟩ :=
    decimalWithin53_program_denotation
      (stdMemBytesOfList (Encoder.limit53.dropLast ++ [0x32])) 16
  have htxt : Encoder.decimalWithin53Text
      ((List.range 16).map
        (stdMemBytesOfList (Encoder.limit53.dropLast ++ [0x32]))) = false := by
    rw [hmap]
    decide
  refine ⟨st, ?_⟩
  rw [hcall, htxt]

theorem witness_decimalWithin53_program_minus :
    ∃ st,
      call decimalWithin53Program ExternOracle.never 128 0
        [stdMemSliceArg 17]
        (stdMemInputState
          (stdMemBytesOfList (0x2D :: Encoder.limit53)) 17) =
        .ok (.scalar (.bool true)) st := by
  have hlen : (0x2D :: Encoder.limit53).length = 17 := by decide
  have hmap : (List.range 17).map
      (stdMemBytesOfList (0x2D :: Encoder.limit53)) =
      0x2D :: Encoder.limit53 := by
    rw [← hlen]
    exact stdMem_map_range_bytesOfList (0x2D :: Encoder.limit53)
  obtain ⟨st, hcall, _⟩ :=
    decimalWithin53_program_denotation
      (stdMemBytesOfList (0x2D :: Encoder.limit53)) 17
  have htxt : Encoder.decimalWithin53Text
      ((List.range 17).map
        (stdMemBytesOfList (0x2D :: Encoder.limit53))) = true := by
    rw [hmap]
    decide
  refine ⟨st, ?_⟩
  rw [hcall, htxt]

theorem witness_decimalWithin64_program_limits :
    (∃ st,
      call decimalWithin64Program ExternOracle.never 128 0
        [stdMemSliceArg 20, .scalar (.bool false)]
        (stdMemInputState (stdMemBytesOfList Encoder.limit64Pos) 20) =
        .ok (.scalar (.bool true)) st) ∧
    (∃ st,
      call decimalWithin64Program ExternOracle.never 128 0
        [stdMemSliceArg 20, .scalar (.bool true)]
        (stdMemInputState (stdMemBytesOfList (0x2D :: Encoder.limit64Neg)) 20) =
        .ok (.scalar (.bool true)) st) ∧
    (∃ st,
      call decimalWithin64Program ExternOracle.never 128 0
        [stdMemSliceArg 20, .scalar (.bool false)]
        (stdMemInputState
          (stdMemBytesOfList (Encoder.limit64Pos.dropLast ++ [0x36])) 20) =
        .ok (.scalar (.bool false)) st) := by
  have hmapPos : (List.range 20).map
      (stdMemBytesOfList Encoder.limit64Pos) = Encoder.limit64Pos := by
    rw [← Encoder.limit64Pos_length]
    exact stdMem_map_range_bytesOfList Encoder.limit64Pos
  have hmapNeg : (List.range 20).map
      (stdMemBytesOfList (0x2D :: Encoder.limit64Neg)) =
      0x2D :: Encoder.limit64Neg := by
    have hlen : (0x2D :: Encoder.limit64Neg).length = 20 := by decide
    rw [← hlen]
    exact stdMem_map_range_bytesOfList (0x2D :: Encoder.limit64Neg)
  have hmapRej : (List.range 20).map
      (stdMemBytesOfList (Encoder.limit64Pos.dropLast ++ [0x36])) =
      Encoder.limit64Pos.dropLast ++ [0x36] := by
    have hlen : (Encoder.limit64Pos.dropLast ++ [0x36]).length = 20 := by decide
    rw [← hlen]
    exact stdMem_map_range_bytesOfList (Encoder.limit64Pos.dropLast ++ [0x36])
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨st, hcall, _⟩ :=
      decimalWithin64_program_denotation
        (stdMemBytesOfList Encoder.limit64Pos) 20 false
    have htxt : Encoder.decimalWithin64Text
        ((List.range 20).map (stdMemBytesOfList Encoder.limit64Pos)) false = true := by
      rw [hmapPos]
      decide
    refine ⟨st, ?_⟩
    rw [hcall, htxt]
  · obtain ⟨st, hcall, _⟩ :=
      decimalWithin64_program_denotation
        (stdMemBytesOfList (0x2D :: Encoder.limit64Neg)) 20 true
    have htxt : Encoder.decimalWithin64Text
        ((List.range 20).map
          (stdMemBytesOfList (0x2D :: Encoder.limit64Neg))) true = true := by
      rw [hmapNeg]
      decide
    refine ⟨st, ?_⟩
    rw [hcall, htxt]
  · obtain ⟨st, hcall, _⟩ :=
      decimalWithin64_program_denotation
        (stdMemBytesOfList (Encoder.limit64Pos.dropLast ++ [0x36])) 20 false
    have htxt : Encoder.decimalWithin64Text
        ((List.range 20).map
          (stdMemBytesOfList (Encoder.limit64Pos.dropLast ++ [0x36]))) false = false := by
      rw [hmapRej]
      decide
    refine ⟨st, ?_⟩
    rw [hcall, htxt]

theorem witness_stringLitAlloc_9007199254740991 :
    (stringLitAlloc "9007199254740991").extent = 16 ∧
    (stringLitAlloc "9007199254740991").bytes 0 = 0x39 ∧
    (stringLitAlloc "9007199254740991").init 0 = true := by
  decide

#print axioms stdMemOrderPins_count
#print axioms stdMemOrderPins_digests
#print axioms byteOrderCode_byteLe
#print axioms memOrderLe_byteLe
#print axioms decimalWithin53_program_wf
#print axioms decimalWithin64_program_wf
#print axioms decimalWithin53_program_denotation
#print axioms decimalWithin64_program_denotation
#print axioms decimalWithin53_source_refines_intValueInRange
#print axioms decimalWithin64_source_refines_intKeyInRange
#print axioms witness_decimalWithin53_program_bounds
#print axioms witness_decimalWithin53_program_reject
#print axioms witness_decimalWithin53_program_minus
#print axioms witness_decimalWithin64_program_limits
#print axioms witness_stringLitAlloc_9007199254740991

end Zjson.Theory.ZigSubset.SourceClosure
