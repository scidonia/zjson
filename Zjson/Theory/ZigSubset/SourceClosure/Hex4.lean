/-
The source denotation of the shipped `Hex4`/`hex4At` slice
(`python/src/zigolean_fused_ext.zig:133-149`): the source encoder produces
`hex4AtProgram` from the exact slice, and the program reads four bytes through
the `@as(*align(1) const u32, @ptrCast(p)).*` load, indexes the pinned
`hex_nibble` table, and returns the `Hex4` struct with the source's bitwise
code-point and validity expressions.  The load is little-endian through the
Z0 pointer model, matching the source target ordering.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model

/-- The four bytes a `hex4At` pointer reads, as the little-endian word. -/
def hexWord (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + (b1.toNat * 256 + (b2.toNat * 65536 + b3.toNat * 16777216))

/-- The source `hex4At` code-point expression over the four source bytes. -/
def hex4Cp (b0 b1 b2 b3 : UInt8) : Nat :=
  Nat.shiftLeft (hexNibbleByte b0) 12 |||
    Nat.shiftLeft (hexNibbleByte b1) 8 |||
    Nat.shiftLeft (hexNibbleByte b2) 4 |||
    hexNibbleByte b3

/-- The source `hex4At` validity expression: the OR of the four table bytes is
below 16 exactly when every byte is a hexadecimal digit. -/
def hex4Ok (b0 b1 b2 b3 : UInt8) : Bool :=
  decide ((hexNibbleByte b0 ||| hexNibbleByte b1 |||
    hexNibbleByte b2 ||| hexNibbleByte b3) < 16)

private theorem hexNibbleByte_lt256 (b : UInt8) :
    hexNibbleByte b < 256 := by
  have hb := b.toNat_lt
  unfold hexNibbleByte
  by_cases h1 : (0x30 : UInt8) ≤ b ∧ b ≤ 0x39
  · simp [h1]; omega
  · simp only [h1, if_false]
    by_cases h2 : (0x61 : UInt8) ≤ b ∧ b ≤ 0x66
    · simp [h2]; omega
    · simp only [h2, if_false]
      by_cases h3 : (0x41 : UInt8) ≤ b ∧ b ≤ 0x46
      · simp [h3]; omega
      · simp [h3]

def hexAlloc (b0 b1 b2 b3 : UInt8) : Alloc :=
  { extent := 4
    bytes := fun j =>
      if j = 0 then b0 else if j = 1 then b1 else if j = 2 then b2 else
        if j = 3 then b3 else 0
    init := fun j => decide (j < 4) }

def hexHeap (b0 b1 b2 b3 : UInt8) : Heap :=
  Heap.empty.setAlloc 0 (hexAlloc b0 b1 b2 b3)

def hexManyPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

def hexSinglePtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u32, isConst := true, many := false }

def hexArgVal : Val := .manyPtr hexManyPtr Ty.u8

def hexStartState (b0 b1 b2 b3 : UInt8) : State :=
  { initialState with heap := hexHeap b0 b1 b2 b3 }

private theorem hexHeap_lookup (b0 b1 b2 b3 : UInt8) :
    (hexHeap b0 b1 b2 b3).lookup 0 = some (hexAlloc b0 b1 b2 b3) := by
  simp [hexHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem hexAlloc_uninit (b0 b1 b2 b3 : UInt8) :
    Ptr.uninit? (hexAlloc b0 b1 b2 b3) 0 4 = none := by
  simp [Ptr.uninit?, hexAlloc, Alloc.readable, Alloc.inBounds]

private theorem shiftLeft_to_mul (a k : Nat) :
    Nat.shiftLeft a k = a * 2 ^ k := Nat.shiftLeft_eq a k

private theorem hexWord_lt (b0 b1 b2 b3 : UInt8) :
    hexWord b0 b1 b2 b3 < 2 ^ 32 := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  unfold hexWord
  omega

private theorem lowByte_word (b0 b1 b2 b3 : UInt8) :
    hexWord b0 b1 b2 b3 &&& 0xFF = b0.toNat := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (2 : Nat) ^ 8 = 256 by decide]
  unfold hexWord
  omega

private theorem byte1_word (b0 b1 b2 b3 : UInt8) :
    (hexWord b0 b1 b2 b3 >>> 8) &&& 0xFF = b1.toNat := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  rw [Nat.shiftRight_eq_div_pow,
    show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (2 : Nat) ^ 8 = 256 by decide]
  unfold hexWord
  omega

private theorem byte2_word (b0 b1 b2 b3 : UInt8) :
    (hexWord b0 b1 b2 b3 >>> 16) &&& 0xFF = b2.toNat := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  rw [Nat.shiftRight_eq_div_pow,
    show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (2 : Nat) ^ 16 = 65536 by decide, show (2 : Nat) ^ 8 = 256 by decide]
  unfold hexWord
  omega

private theorem byte3_word (b0 b1 b2 b3 : UInt8) :
    hexWord b0 b1 b2 b3 >>> 24 = b3.toNat := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 24 = 16777216 by decide]
  unfold hexWord
  omega

private theorem bytesNat_hexAlloc (b0 b1 b2 b3 : UInt8) :
    Ptr.bytesNat (hexAlloc b0 b1 b2 b3) 0 4 = hexWord b0 b1 b2 b3 := by
  simp [Ptr.bytesNat, hexAlloc, hexWord, Nat.shiftLeft_eq]
  omega

private theorem hexPtr_readWord (b0 b1 b2 b3 : UInt8) :
    Ptr.read? hexSinglePtr (hexHeap b0 b1 b2 b3) 0 =
      .ok (hexWord b0 b1 b2 b3) := by
  have hlookup := hexHeap_lookup b0 b1 b2 b3
  have hfault : Ptr.readFault? hexSinglePtr (hexHeap b0 b1 b2 b3) 0 = none := by
    simp [Ptr.readFault?, hexSinglePtr, hlookup, hexAlloc_uninit, Ptr.uninit?,
      Alloc.readable, Alloc.inBounds, hexAlloc]
  unfold Ptr.read?
  rw [hfault]
  simp only [hexSinglePtr]
  rw [hlookup]
  simp [bytesNat_hexAlloc]

private theorem readVal_u32_generic (p : PtrDesc) (h : Heap) (i n : Nat)
    (v : Val) (hbytes : p.elem.bytes = 4)
    (hread : Ptr.read? p h i = .ok n)
    (hval : Val.ofIntAt? Ty.u32 n = some v) :
    PtrOps.readVal? p Ty.u32 h i = .ok v := by
  unfold PtrOps.readVal?
  have hsz : Ty.u32.byteSize? = some 4 := rfl
  rw [hsz, hbytes]
  simp only [hread]
  change (match Val.ofIntAt? Ty.u32 n with
    | some w => Except.ok w
    | none => Except.error AccessFault.unsupportedLayout) = Except.ok v
  rw [hval]

private theorem hexHeap_readWord (b0 b1 b2 b3 : UInt8) :
    PtrOps.readVal? hexSinglePtr Ty.u32 (hexHeap b0 b1 b2 b3) 0 =
      .ok (.scalar (.int false 32 (hexWord b0 b1 b2 b3))) := by
  have hlt := hexWord_lt b0 b1 b2 b3
  have hof : Val.ofIntAt? Ty.u32 (hexWord b0 b1 b2 b3) =
      some (.scalar (.int false 32 (hexWord b0 b1 b2 b3))) := by
    unfold Val.ofIntAt? SVal.ofIntAt?
    dsimp only [Ty.u32]
    rw [if_pos hlt]
    rfl
  exact readVal_u32_generic hexSinglePtr (hexHeap b0 b1 b2 b3) 0
    (hexWord b0 b1 b2 b3) (.scalar (.int false 32 (hexWord b0 b1 b2 b3)))
    rfl (hexPtr_readWord b0 b1 b2 b3) hof

/-! ## Encoder/run helper lemmas -/

private abbrev s100 : Span := ⟨0, 100⟩

private theorem runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem runTask_expr_deref (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (e : Expr)
    (d : PtrDesc) (elem : Ty) (v : Val) (st' : State)
    (he : runTask p o fuel (.expr st e) =
      .ev (.ok (.singlePtr d elem) st'))
    (hread : liftAccessExcept (PtrOps.readElem? d elem st'.heap) = .ok v) :
    runTask p o (fuel + 1) (.expr st (.deref s ty e)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hread]

private theorem runTask_expr_tableConst (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (name : String)
    (d : TableDecl) (v : Val)
    (hfind : p.tables.find? (fun d => d.name == name) = some d)
    (hty : (d.ty == ty) = true)
    (hval : d.value.toVal? ty = some v) :
    runTask p o (fuel + 1) (.expr st (.tableConst s ty name)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [hfind, hty, hval]

private theorem runTask_expr_index_same (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (e i : Expr)
    (vbase vindex v : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok vbase st))
    (hi : runTask p o fuel (.expr st i) = .ev (.ok vindex st))
    (hindex : evalIndex st.heap vbase vindex = .ok v) :
    runTask p o (fuel + 1) (.expr st (.index s ty e i)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hi, hindex]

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

private theorem evalBin_bitAnd_u32 (a b : Nat) :
    evalBin .bitAnd (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 (a &&& b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_bitOr_u32 (a b : Nat) :
    evalBin .bitOr (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 (a ||| b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_shr_u32 (a b : Nat) (hb : b < 32) :
    evalBin .shr (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 (a / 2 ^ b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, hb]

private theorem evalBin_shl_u32 (a b : Nat) (hb : b < 32) :
    evalBin .shl (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 ((a * 2 ^ b) % 2 ^ 32))) := by
  simp [evalBin, Val.ty?, Val.asNat?, hb]

private theorem evalBin_lt_u32 (a b : Nat) :
    evalBin .lt (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.bool (decide (a < b)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalCast_ascribe_u8_u32 (n : Nat) (hn : n < 256) :
    evalCast .ascribe Ty.u32 (.scalar (.int false 8 n)) =
      .ok (.scalar (.int false 32 n)) := by
  have hn32 : n < 2 ^ 32 := by omega
  simp [evalCast, hn, hn32]

private theorem evalCast_intCast_u32_usize (n : Nat) (hn : n < 2 ^ 32) :
    evalCast .intCast Ty.usize (.scalar (.int false 32 n)) =
      .ok (.scalar (.int false 64 n)) := by
  have hn64 : n < 2 ^ 64 := by omega
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hn64]

private theorem evalCast_ptrCast_hex :
    evalCast .ptrCast (.ptr true Ty.u32) (.manyPtr hexManyPtr Ty.u8) =
      .ok (.singlePtr hexSinglePtr Ty.u32) := by
  simp [evalCast, Ty.toCoreTy?, hexManyPtr, hexSinglePtr, Val.ty?]

private theorem evalCast_ascribe_hexPtr :
    evalCast .ascribe (.ptr true Ty.u32) (.singlePtr hexSinglePtr Ty.u32) =
      .ok (.singlePtr hexSinglePtr Ty.u32) := by
  simp [evalCast, ty_beq_self, hexSinglePtr]

private theorem hexNibbleTable_find :
    hex4AtProgram.tables.find? (fun d => d.name == "hex_nibble") =
      some hexNibbleTable := by
  simp [hex4AtProgram, hexNibbleTable]

private theorem hexNibbleTable_ty :
    (hexNibbleTable.ty == (.array 256 Ty.u8)) = true := by
  simp [hexNibbleTable, ty_beq_self]

private theorem hexNibbleValue_toVal :
    hexNibbleValue.toVal? (.array 256 Ty.u8) =
      some (.array Ty.u8
        ((List.range 256).map fun i =>
          .scalar (.int false 8 (hexNibbleByte (UInt8.ofNat i))))) := by
  unfold hexNibbleValue
  simp only [TableVal.toVal?]
  have hlist : ∀ (xs : List Nat),
      TableVal.toValList? Ty.u8
        (xs.map fun i => .scalar (hexNibbleByte (UInt8.ofNat i))) =
      some (xs.map fun i =>
        .scalar (.int false 8 (hexNibbleByte (UInt8.ofNat i)))) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        have hlt := hexNibbleByte_lt256 (UInt8.ofNat x)
        have hhead : TableVal.toVal? Ty.u8
            (.scalar (hexNibbleByte (UInt8.ofNat x))) =
            some (.scalar (.int false 8 (hexNibbleByte (UInt8.ofNat x)))) := by
          simp [TableVal.toVal?, SVal.ofIntAt?, hlt]
        simp [List.map_cons, TableVal.toValList?, hhead, ih]
  have hlen : ((List.range 256).map fun i =>
      (TableVal.scalar (hexNibbleByte (UInt8.ofNat i)))).length = 256 := by
    simp
  simp only [hlen, if_true]
  simpa using hlist (List.range 256)

private theorem range_map_get? {α : Type} (f : Nat → α) {n i : Nat}
    (hi : i < n) :
    ((List.range n).map f)[i]? = some (f i) := by
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem evalIndex_hexTable (h : Heap) (n : Nat) (hn : n < 256) :
    evalIndex h
      (.array Ty.u8
        ((List.range 256).map fun i =>
          .scalar (.int false 8 (hexNibbleByte (UInt8.ofNat i)))))
      (.scalar (.int false 64 n)) =
      .ok (.scalar (.int false 8 (hexNibbleByte (UInt8.ofNat n)))) := by
  have hget : ((List.range 256).map fun i =>
      (Val.scalar (.int false 8 (hexNibbleByte (UInt8.ofNat i)))))[n]? =
      some (Val.scalar (.int false 8 (hexNibbleByte (UInt8.ofNat n)))) :=
    range_map_get? (fun i =>
      Val.scalar (.int false 8 (hexNibbleByte (UInt8.ofNat i)))) hn
  simp [evalIndex, Val.asNat?, hget]

private theorem hexNibbleExpr_run (p : Program) (o : ExternOracle)
    (K : Nat) (st : State) (maskEx : Expr) (maskVal : Nat)
    (hmask : runTask p o K (.expr st maskEx) =
      .ev (.ok (.scalar (.int false 32 maskVal)) st))
    (hfind : p.tables.find? (fun d => d.name == "hex_nibble") =
      some hexNibbleTable)
    (hlt : maskVal < 256) :
    runTask p o (K + 3) (.expr st
      (.cast s100 .ascribe Ty.u32
        (.index s100 Ty.u8
          (.tableConst s100 (.array 256 Ty.u8) "hex_nibble")
          (.cast s100 .intCast Ty.usize maskEx)))) =
      .ev (.ok (.scalar (.int false 32
        (hexNibbleByte (UInt8.ofNat maskVal)))) st) := by
  have hlt32 : maskVal < 2 ^ 32 := by omega
  have hcastIdx : runTask p o (K + 1) (.expr st
      (.cast s100 .intCast Ty.usize maskEx)) =
      .ev (.ok (.scalar (.int false 64 maskVal)) st) :=
    runTask_expr_cast p o K st s100 .intCast Ty.usize maskEx
      (.scalar (.int false 32 maskVal)) st (.scalar (.int false 64 maskVal))
      hmask (evalCast_intCast_u32_usize maskVal hlt32)
  have htable : runTask p o (K + 1) (.expr st
      (.tableConst s100 (.array 256 Ty.u8) "hex_nibble")) =
      .ev (.ok (.array Ty.u8
        ((List.range 256).map fun i =>
          .scalar (.int false 8 (hexNibbleByte (UInt8.ofNat i))))) st) :=
    runTask_expr_tableConst p o K st s100 (.array 256 Ty.u8) "hex_nibble"
      hexNibbleTable _ hfind hexNibbleTable_ty hexNibbleValue_toVal
  have hidx : runTask p o (K + 2) (.expr st
      (.index s100 Ty.u8
        (.tableConst s100 (.array 256 Ty.u8) "hex_nibble")
        (.cast s100 .intCast Ty.usize maskEx))) =
      .ev (.ok (.scalar (.int false 8
        (hexNibbleByte (UInt8.ofNat maskVal)))) st) :=
    runTask_expr_index_same p o (K + 1) st s100 Ty.u8 _ _
      (.array Ty.u8 ((List.range 256).map fun i =>
        .scalar (.int false 8 (hexNibbleByte (UInt8.ofNat i)))))
      (.scalar (.int false 64 maskVal))
      (.scalar (.int false 8 (hexNibbleByte (UInt8.ofNat maskVal))))
      htable hcastIdx (evalIndex_hexTable st.heap maskVal hlt)
  exact runTask_expr_cast p o (K + 2) st s100 .ascribe Ty.u32
    (.index s100 Ty.u8
      (.tableConst s100 (.array 256 Ty.u8) "hex_nibble")
      (.cast s100 .intCast Ty.usize maskEx))
    (.scalar (.int false 8 (hexNibbleByte (UInt8.ofNat maskVal)))) st
    (.scalar (.int false 32 (hexNibbleByte (UInt8.ofNat maskVal))))
    hidx (evalCast_ascribe_u8_u32 _ (hexNibbleByte_lt256 _))

private theorem runLocalW (p : Program) (o : ExternOracle) (st : State)
    (F : Nat) (w : Nat)
    (h : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 32 w), .const⟩) :
    runTask p o (F + 1) (.expr st (.local s100 1 Ty.u32)) =
      .ev (.ok (.scalar (.int false 32 w)) st) :=
  runTask_expr_local p o F st s100 1 Ty.u32
    ⟨1, .scalar (.int false 32 w), .const⟩ h

private theorem runU32Lit (p : Program) (o : ExternOracle) (st : State)
    (F n : Nat) (hn : n < 2 ^ 32) :
    runTask p o (F + 1) (.expr st (.intLit s100 Ty.u32 n)) =
      .ev (.ok (.scalar (.int false 32 n)) st) :=
  runTask_expr_intLit p o F st s100 Ty.u32 n
    (.scalar (.int false 32 n)) (by simp [Val.ofIntAt?, SVal.ofIntAt?, hn])

private theorem runLocalH (p : Program) (o : ExternOracle) (st : State)
    (F : Nat) (id : LocalId) (n : Nat)
    (h : Env.lookup st.env id =
      some ⟨id, .scalar (.int false 32 n), .const⟩) :
    runTask p o (F + 1) (.expr st (.local s100 id Ty.u32)) =
      .ev (.ok (.scalar (.int false 32 n)) st) :=
  runTask_expr_local p o F st s100 id Ty.u32
    ⟨id, .scalar (.int false 32 n), .const⟩ h

theorem hex4At_program_wf : hex4AtProgram.wf = true := by
  decide

/-- The source-encoded `hex4At` program denotes the source function over four
initialized bytes: for every byte quadruple it returns the `Hex4` struct with
the source bitwise code-point and validity expressions. -/
theorem hex4At_program_denotation (b0 b1 b2 b3 : UInt8) :
    ∃ v st, call hex4AtProgram ExternOracle.never 100 hex4AtProgram.entry
        [hexArgVal] (hexStartState b0 b1 b2 b3) = .ok v st ∧
      v = .strct hex4Ty
        [("cp", .scalar (.int false 32 (hex4Cp b0 b1 b2 b3))),
         ("ok", .scalar (.bool (hex4Ok b0 b1 b2 b3)))] := by
  let p : Program := hex4AtProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := hex4AtFunc
  let st0 : State := hexStartState b0 b1 b2 b3
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params [hexArgVal], defers := [] }
  let w := hexWord b0 b1 b2 b3
  let wVal : Val := .scalar (.int false 32 w)
  let n0 := hexNibbleByte b0
  let n1 := hexNibbleByte b1
  let n2 := hexNibbleByte b2
  let n3 := hexNibbleByte b3
  let h0Val : Val := .scalar (.int false 32 n0)
  let h1Val : Val := .scalar (.int false 32 n1)
  let h2Val : Val := .scalar (.int false 32 n2)
  let h3Val : Val := .scalar (.int false 32 n3)
  let mask0 : Expr :=
    .binop s100 Ty.u32 .bitAnd (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 0xFF)
  let mask1 : Expr :=
    .binop s100 Ty.u32 .bitAnd
      (.binop s100 Ty.u32 .shr (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 8))
      (.intLit s100 Ty.u32 0xFF)
  let mask2 : Expr :=
    .binop s100 Ty.u32 .bitAnd
      (.binop s100 Ty.u32 .shr (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 16))
      (.intLit s100 Ty.u32 0xFF)
  let mask3 : Expr :=
    .binop s100 Ty.u32 .shr (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 24)
  let nibbleExpr (maskEx : Expr) : Expr :=
    .cast s100 .ascribe Ty.u32
      (.index s100 Ty.u8
        (.tableConst s100 (.array 256 Ty.u8) "hex_nibble")
        (.cast s100 .intCast Ty.usize maskEx))
  -- Pointer load at fuel 97.
  have hlookupP : Env.lookup stEntry.env 0 =
      some ⟨0, hexArgVal, .const⟩ := by
    simp [stEntry, st0, hexStartState, f, hex4AtFunc, Env.ofParams, Env.lookup,
      hexArgVal]
  have hPLocal : runTask p o 94
      (.expr stEntry (.local s100 0 (.manyPtr true Ty.u8))) =
      .ev (.ok hexArgVal stEntry) :=
    runTask_expr_local p o 93 stEntry s100 0 (.manyPtr true Ty.u8)
      ⟨0, hexArgVal, .const⟩ hlookupP
  have hPtrCast : runTask p o 95 (.expr stEntry
      (.cast s100 .ptrCast (.ptr true Ty.u32)
        (.local s100 0 (.manyPtr true Ty.u8)))) =
      .ev (.ok (.singlePtr hexSinglePtr Ty.u32) stEntry) :=
    runTask_expr_cast p o 94 stEntry s100 .ptrCast (.ptr true Ty.u32)
      (.local s100 0 (.manyPtr true Ty.u8)) hexArgVal stEntry
      (.singlePtr hexSinglePtr Ty.u32) hPLocal evalCast_ptrCast_hex
  have hAsCast : runTask p o 96 (.expr stEntry
      (.cast s100 .ascribe (.ptr true Ty.u32)
        (.cast s100 .ptrCast (.ptr true Ty.u32)
          (.local s100 0 (.manyPtr true Ty.u8))))) =
      .ev (.ok (.singlePtr hexSinglePtr Ty.u32) stEntry) :=
    runTask_expr_cast p o 95 stEntry s100 .ascribe (.ptr true Ty.u32)
      (.cast s100 .ptrCast (.ptr true Ty.u32)
        (.local s100 0 (.manyPtr true Ty.u8)))
      (.singlePtr hexSinglePtr Ty.u32) stEntry
      (.singlePtr hexSinglePtr Ty.u32) hPtrCast evalCast_ascribe_hexPtr
  have hRead : liftAccessExcept
      (PtrOps.readElem? hexSinglePtr Ty.u32 stEntry.heap) = .ok wVal := by
    simp only [PtrOps.readElem?]
    have hst : stEntry.heap = hexHeap b0 b1 b2 b3 := rfl
    rw [hst]
    have h := hexHeap_readWord b0 b1 b2 b3
    rw [h]
    simp only [liftAccessExcept, wVal, w]
  have hDeref : runTask p o 97 (.expr stEntry
      (.deref s100 Ty.u32
        (.cast s100 .ascribe (.ptr true Ty.u32)
          (.cast s100 .ptrCast (.ptr true Ty.u32)
            (.local s100 0 (.manyPtr true Ty.u8)))))) =
      .ev (.ok wVal stEntry) :=
    runTask_expr_deref p o 96 stEntry s100 Ty.u32 _
      hexSinglePtr Ty.u32 wVal stEntry hAsCast hRead
  -- Declaration chain states.
  let stW : State := { stEntry with env := ⟨1, wVal, .const⟩ :: stEntry.env }
  let stH0 : State := { stW with env := ⟨2, h0Val, .const⟩ :: stW.env }
  let stH1 : State := { stW with env := ⟨3, h1Val, .const⟩ :: stH0.env }
  let stH2 : State := { stW with env := ⟨4, h2Val, .const⟩ :: stH1.env }
  let stH3 : State := { stW with env := ⟨5, h3Val, .const⟩ :: stH2.env }
  have hLookupW_in_W : Env.lookup stW.env 1 =
      some ⟨1, wVal, .const⟩ := by simp [stW, Env.lookup]
  have hLookupW_in_H0 : Env.lookup stH0.env 1 =
      some ⟨1, wVal, .const⟩ := by simp [stH0, stW, Env.lookup]
  have hLookupW_in_H1 : Env.lookup stH1.env 1 =
      some ⟨1, wVal, .const⟩ := by simp [stH1, stH0, stW, Env.lookup]
  have hLookupW_in_H2 : Env.lookup stH2.env 1 =
      some ⟨1, wVal, .const⟩ := by simp [stH2, stH1, stH0, stW, Env.lookup]
  -- h0 mask and init (fuel 96).
  have hW92 : runTask p o 92 (.expr stW (.local s100 1 Ty.u32)) =
      .ev (.ok wVal stW) := by
    have h := runLocalW p o stW 91 w (by simpa [wVal] using hLookupW_in_W)
    simpa [wVal] using h
  have hFF92 : runTask p o 92 (.expr stW (.intLit s100 Ty.u32 0xFF)) =
      .ev (.ok (.scalar (.int false 32 0xFF)) stW) :=
    runU32Lit p o stW 91 0xFF (by decide)
  have hMask0 : runTask p o 93 (.expr stW mask0) =
      .ev (.ok (.scalar (.int false 32 b0.toNat)) stW) := by
    have h := runTask_expr_binop p o 92 stW s100 Ty.u32 .bitAnd
      (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 0xFF)
      wVal (.scalar (.int false 32 0xFF))
      (.scalar (.int false 32 (w &&& 0xFF))) hW92 hFF92
      (evalBin_bitAnd_u32 w 0xFF)
    simpa [w, lowByte_word b0 b1 b2 b3] using h
  have hN0 : runTask p o 96 (.expr stW (nibbleExpr mask0)) =
      .ev (.ok h0Val stW) := by
    have h := hexNibbleExpr_run p o 93 stW mask0 b0.toNat hMask0
      hexNibbleTable_find (by have := b0.toNat_lt; omega)
    simpa [nibbleExpr, h0Val, n0, UInt8.ofNat_toNat] using h
  -- h1 mask and init at stH0 (fuel 95).
  have hW90 : runTask p o 90 (.expr stH0 (.local s100 1 Ty.u32)) =
      .ev (.ok wVal stH0) := by
    have h := runLocalW p o stH0 89 w (by simpa [wVal] using hLookupW_in_H0)
    simpa [wVal] using h
  have h8_90 : runTask p o 90 (.expr stH0 (.intLit s100 Ty.u32 8)) =
      .ev (.ok (.scalar (.int false 32 8)) stH0) :=
    runU32Lit p o stH0 89 8 (by decide)
  have hShr8 : runTask p o 91 (.expr stH0
      (.binop s100 Ty.u32 .shr (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 8))) =
      .ev (.ok (.scalar (.int false 32 (w / 2 ^ 8))) stH0) :=
    runTask_expr_binop p o 90 stH0 s100 Ty.u32 .shr
      (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 8)
      wVal (.scalar (.int false 32 8))
      (.scalar (.int false 32 (w / 2 ^ 8))) hW90 h8_90
      (evalBin_shr_u32 w 8 (by decide))
  have hFF91 : runTask p o 91 (.expr stH0 (.intLit s100 Ty.u32 0xFF)) =
      .ev (.ok (.scalar (.int false 32 0xFF)) stH0) :=
    runU32Lit p o stH0 90 0xFF (by decide)
  have hMask1 : runTask p o 92 (.expr stH0 mask1) =
      .ev (.ok (.scalar (.int false 32 b1.toNat)) stH0) := by
    have h := runTask_expr_binop p o 91 stH0 s100 Ty.u32 .bitAnd
      (.binop s100 Ty.u32 .shr (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 8))
      (.intLit s100 Ty.u32 0xFF)
      (.scalar (.int false 32 (w / 2 ^ 8)))
      (.scalar (.int false 32 0xFF))
      (.scalar (.int false 32 ((w / 2 ^ 8) &&& 0xFF))) hShr8 hFF91
      (evalBin_bitAnd_u32 _ 0xFF)
    have h1 := byte1_word b0 b1 b2 b3
    rw [Nat.shiftRight_eq_div_pow] at h1
    simpa [w, h1] using h
  have hN1 : runTask p o 95 (.expr stH0 (nibbleExpr mask1)) =
      .ev (.ok h1Val stH0) := by
    have h := hexNibbleExpr_run p o 92 stH0 mask1 b1.toNat hMask1
      hexNibbleTable_find (by have := b1.toNat_lt; omega)
    simpa [nibbleExpr, h1Val, n1, UInt8.ofNat_toNat] using h
  -- h2 mask and init at stH1 (fuel 94).
  have hW89 : runTask p o 89 (.expr stH1 (.local s100 1 Ty.u32)) =
      .ev (.ok wVal stH1) := by
    have h := runLocalW p o stH1 88 w (by simpa [wVal] using hLookupW_in_H1)
    simpa [wVal] using h
  have h16_89 : runTask p o 89 (.expr stH1 (.intLit s100 Ty.u32 16)) =
      .ev (.ok (.scalar (.int false 32 16)) stH1) :=
    runU32Lit p o stH1 88 16 (by decide)
  have hShr16 : runTask p o 90 (.expr stH1
      (.binop s100 Ty.u32 .shr (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 16))) =
      .ev (.ok (.scalar (.int false 32 (w / 2 ^ 16))) stH1) :=
    runTask_expr_binop p o 89 stH1 s100 Ty.u32 .shr
      (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 16)
      wVal (.scalar (.int false 32 16))
      (.scalar (.int false 32 (w / 2 ^ 16))) hW89 h16_89
      (evalBin_shr_u32 w 16 (by decide))
  have hFF90 : runTask p o 90 (.expr stH1 (.intLit s100 Ty.u32 0xFF)) =
      .ev (.ok (.scalar (.int false 32 0xFF)) stH1) :=
    runU32Lit p o stH1 89 0xFF (by decide)
  have hMask2 : runTask p o 91 (.expr stH1 mask2) =
      .ev (.ok (.scalar (.int false 32 b2.toNat)) stH1) := by
    have h := runTask_expr_binop p o 90 stH1 s100 Ty.u32 .bitAnd
      (.binop s100 Ty.u32 .shr (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 16))
      (.intLit s100 Ty.u32 0xFF)
      (.scalar (.int false 32 (w / 2 ^ 16)))
      (.scalar (.int false 32 0xFF))
      (.scalar (.int false 32 ((w / 2 ^ 16) &&& 0xFF))) hShr16 hFF90
      (evalBin_bitAnd_u32 _ 0xFF)
    have h2 := byte2_word b0 b1 b2 b3
    rw [Nat.shiftRight_eq_div_pow] at h2
    simpa [w, h2] using h
  have hN2 : runTask p o 94 (.expr stH1 (nibbleExpr mask2)) =
      .ev (.ok h2Val stH1) := by
    have h := hexNibbleExpr_run p o 91 stH1 mask2 b2.toNat hMask2
      hexNibbleTable_find (by have := b2.toNat_lt; omega)
    simpa [nibbleExpr, h2Val, n2, UInt8.ofNat_toNat] using h
  -- h3 mask and init at stH2 (fuel 93).
  have hW89b : runTask p o 89 (.expr stH2 (.local s100 1 Ty.u32)) =
      .ev (.ok wVal stH2) := by
    have h := runLocalW p o stH2 88 w (by simpa [wVal] using hLookupW_in_H2)
    simpa [wVal] using h
  have h24_89 : runTask p o 89 (.expr stH2 (.intLit s100 Ty.u32 24)) =
      .ev (.ok (.scalar (.int false 32 24)) stH2) :=
    runU32Lit p o stH2 88 24 (by decide)
  have hMask3 : runTask p o 90 (.expr stH2 mask3) =
      .ev (.ok (.scalar (.int false 32 b3.toNat)) stH2) := by
    have h := runTask_expr_binop p o 89 stH2 s100 Ty.u32 .shr
      (.local s100 1 Ty.u32) (.intLit s100 Ty.u32 24)
      wVal (.scalar (.int false 32 24))
      (.scalar (.int false 32 (w / 2 ^ 24))) hW89b h24_89
      (evalBin_shr_u32 w 24 (by decide))
    have h3 := byte3_word b0 b1 b2 b3
    rw [Nat.shiftRight_eq_div_pow] at h3
    simpa [w, h3] using h
  have hN3 : runTask p o 93 (.expr stH2 (nibbleExpr mask3)) =
      .ev (.ok h3Val stH2) := by
    have h := hexNibbleExpr_run p o 90 stH2 mask3 b3.toNat hMask3
      hexNibbleTable_find (by have := b3.toNat_lt; omega)
    simpa [nibbleExpr, h3Val, n3, UInt8.ofNat_toNat] using h
  -- Local lookups in stH3 for the cp and ok expressions.
  have hLookupH0 : Env.lookup stH3.env 2 = some ⟨2, h0Val, .const⟩ := by
    simp [stH3, stH2, stH1, stH0, stW, Env.lookup]
  have hLookupH1 : Env.lookup stH3.env 3 = some ⟨3, h1Val, .const⟩ := by
    simp [stH3, stH2, stH1, stH0, stW, Env.lookup]
  have hLookupH2 : Env.lookup stH3.env 4 = some ⟨4, h2Val, .const⟩ := by
    simp [stH3, stH2, stH1, stH0, stW, Env.lookup]
  have hLookupH3 : Env.lookup stH3.env 5 = some ⟨5, h3Val, .const⟩ := by
    simp [stH3, stH2, stH1, stH0, stW, Env.lookup]
  have hLocal2 : ∀ (F : Nat), runTask p o (F + 1)
      (.expr stH3 (.local s100 2 Ty.u32)) =
      .ev (.ok (.scalar (.int false 32 n0)) stH3) := by
    intro F
    have h := runLocalH p o stH3 F 2 n0 (by simpa [h0Val, n0] using hLookupH0)
    simpa [h0Val, n0] using h
  have hLocal3 : ∀ (F : Nat), runTask p o (F + 1)
      (.expr stH3 (.local s100 3 Ty.u32)) =
      .ev (.ok (.scalar (.int false 32 n1)) stH3) := by
    intro F
    have h := runLocalH p o stH3 F 3 n1 (by simpa [h1Val, n1] using hLookupH1)
    simpa [h1Val, n1] using h
  have hLocal4 : ∀ (F : Nat), runTask p o (F + 1)
      (.expr stH3 (.local s100 4 Ty.u32)) =
      .ev (.ok (.scalar (.int false 32 n2)) stH3) := by
    intro F
    have h := runLocalH p o stH3 F 4 n2 (by simpa [h2Val, n2] using hLookupH2)
    simpa [h2Val, n2] using h
  have hLocal5 : ∀ (F : Nat), runTask p o (F + 1)
      (.expr stH3 (.local s100 5 Ty.u32)) =
      .ev (.ok (.scalar (.int false 32 n3)) stH3) := by
    intro F
    have h := runLocalH p o stH3 F 5 n3 (by simpa [h3Val, n3] using hLookupH3)
    simpa [h3Val, n3] using h
  have hShift0 : (n0 * 2 ^ 12) % 2 ^ 32 = Nat.shiftLeft n0 12 := by
    rw [shiftLeft_to_mul]
    apply Nat.mod_eq_of_lt
    have hlt := hexNibbleByte_lt256 b0
    omega
  have hShift1 : (n1 * 2 ^ 8) % 2 ^ 32 = Nat.shiftLeft n1 8 := by
    rw [shiftLeft_to_mul]
    apply Nat.mod_eq_of_lt
    have hlt := hexNibbleByte_lt256 b1
    omega
  have hShift2 : (n2 * 2 ^ 4) % 2 ^ 32 = Nat.shiftLeft n2 4 := by
    rw [shiftLeft_to_mul]
    apply Nat.mod_eq_of_lt
    have hlt := hexNibbleByte_lt256 b2
    omega
  -- cp expression at fuel 90.
  have hShl0 : runTask p o 87 (.expr stH3
      (.binop s100 Ty.u32 .shl (.local s100 2 Ty.u32) (.intLit s100 Ty.u32 12))) =
      .ev (.ok (.scalar (.int false 32 (Nat.shiftLeft n0 12))) stH3) := by
    have h := runTask_expr_binop p o 86 stH3 s100 Ty.u32 .shl
      (.local s100 2 Ty.u32) (.intLit s100 Ty.u32 12)
      (.scalar (.int false 32 n0)) (.scalar (.int false 32 12))
      (.scalar (.int false 32 ((n0 * 2 ^ 12) % 2 ^ 32)))
      (hLocal2 85) (runU32Lit p o stH3 85 12 (by decide))
      (evalBin_shl_u32 n0 12 (by decide))
    simpa [hShift0] using h
  have hShl1 : runTask p o 87 (.expr stH3
      (.binop s100 Ty.u32 .shl (.local s100 3 Ty.u32) (.intLit s100 Ty.u32 8))) =
      .ev (.ok (.scalar (.int false 32 (Nat.shiftLeft n1 8))) stH3) := by
    have h := runTask_expr_binop p o 86 stH3 s100 Ty.u32 .shl
      (.local s100 3 Ty.u32) (.intLit s100 Ty.u32 8)
      (.scalar (.int false 32 n1)) (.scalar (.int false 32 8))
      (.scalar (.int false 32 ((n1 * 2 ^ 8) % 2 ^ 32)))
      (hLocal3 85) (runU32Lit p o stH3 85 8 (by decide))
      (evalBin_shl_u32 n1 8 (by decide))
    simpa [hShift1] using h
  have hShl2 : runTask p o 88 (.expr stH3
      (.binop s100 Ty.u32 .shl (.local s100 4 Ty.u32) (.intLit s100 Ty.u32 4))) =
      .ev (.ok (.scalar (.int false 32 (Nat.shiftLeft n2 4))) stH3) := by
    have h := runTask_expr_binop p o 87 stH3 s100 Ty.u32 .shl
      (.local s100 4 Ty.u32) (.intLit s100 Ty.u32 4)
      (.scalar (.int false 32 n2)) (.scalar (.int false 32 4))
      (.scalar (.int false 32 ((n2 * 2 ^ 4) % 2 ^ 32)))
      (hLocal4 86) (runU32Lit p o stH3 86 4 (by decide))
      (evalBin_shl_u32 n2 4 (by decide))
    simpa [hShift2] using h
  have hOr01 : runTask p o 88 (.expr stH3
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .shl (.local s100 2 Ty.u32) (.intLit s100 Ty.u32 12))
        (.binop s100 Ty.u32 .shl (.local s100 3 Ty.u32) (.intLit s100 Ty.u32 8)))) =
      .ev (.ok (.scalar (.int false 32
        (Nat.shiftLeft n0 12 ||| Nat.shiftLeft n1 8))) stH3) :=
    runTask_expr_binop p o 87 stH3 s100 Ty.u32 .bitOr
      (.binop s100 Ty.u32 .shl (.local s100 2 Ty.u32) (.intLit s100 Ty.u32 12))
      (.binop s100 Ty.u32 .shl (.local s100 3 Ty.u32) (.intLit s100 Ty.u32 8))
      (.scalar (.int false 32 (Nat.shiftLeft n0 12)))
      (.scalar (.int false 32 (Nat.shiftLeft n1 8)))
      (.scalar (.int false 32 (Nat.shiftLeft n0 12 ||| Nat.shiftLeft n1 8)))
      hShl0 hShl1 (evalBin_bitOr_u32 _ _)
  have hOr012 : runTask p o 89 (.expr stH3
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .bitOr
          (.binop s100 Ty.u32 .shl (.local s100 2 Ty.u32) (.intLit s100 Ty.u32 12))
          (.binop s100 Ty.u32 .shl (.local s100 3 Ty.u32) (.intLit s100 Ty.u32 8)))
        (.binop s100 Ty.u32 .shl (.local s100 4 Ty.u32) (.intLit s100 Ty.u32 4)))) =
      .ev (.ok (.scalar (.int false 32
        (Nat.shiftLeft n0 12 ||| Nat.shiftLeft n1 8 |||
          Nat.shiftLeft n2 4))) stH3) :=
    runTask_expr_binop p o 88 stH3 s100 Ty.u32 .bitOr
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .shl (.local s100 2 Ty.u32) (.intLit s100 Ty.u32 12))
        (.binop s100 Ty.u32 .shl (.local s100 3 Ty.u32) (.intLit s100 Ty.u32 8)))
      (.binop s100 Ty.u32 .shl (.local s100 4 Ty.u32) (.intLit s100 Ty.u32 4))
      (.scalar (.int false 32
        (Nat.shiftLeft n0 12 ||| Nat.shiftLeft n1 8)))
      (.scalar (.int false 32 (Nat.shiftLeft n2 4)))
      (.scalar (.int false 32
        (Nat.shiftLeft n0 12 ||| Nat.shiftLeft n1 8 ||| Nat.shiftLeft n2 4)))
      hOr01 hShl2 (evalBin_bitOr_u32 _ _)
  have hCpExpr : runTask p o 90 (.expr stH3
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .bitOr
          (.binop s100 Ty.u32 .bitOr
            (.binop s100 Ty.u32 .shl (.local s100 2 Ty.u32) (.intLit s100 Ty.u32 12))
            (.binop s100 Ty.u32 .shl (.local s100 3 Ty.u32) (.intLit s100 Ty.u32 8)))
          (.binop s100 Ty.u32 .shl (.local s100 4 Ty.u32) (.intLit s100 Ty.u32 4)))
        (.local s100 5 Ty.u32))) =
      .ev (.ok (.scalar (.int false 32 (hex4Cp b0 b1 b2 b3))) stH3) := by
    have h := runTask_expr_binop p o 89 stH3 s100 Ty.u32 .bitOr
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .bitOr
          (.binop s100 Ty.u32 .shl (.local s100 2 Ty.u32) (.intLit s100 Ty.u32 12))
          (.binop s100 Ty.u32 .shl (.local s100 3 Ty.u32) (.intLit s100 Ty.u32 8)))
        (.binop s100 Ty.u32 .shl (.local s100 4 Ty.u32) (.intLit s100 Ty.u32 4)))
      (.local s100 5 Ty.u32)
      (.scalar (.int false 32
        (Nat.shiftLeft n0 12 ||| Nat.shiftLeft n1 8 ||| Nat.shiftLeft n2 4)))
      (.scalar (.int false 32 n3))
      (.scalar (.int false 32
        (Nat.shiftLeft n0 12 ||| Nat.shiftLeft n1 8 |||
          Nat.shiftLeft n2 4 ||| n3)))
      hOr012 (hLocal5 88) (evalBin_bitOr_u32 _ _)
    simpa [hex4Cp, n0, n1, n2, n3] using h
  -- ok expression at fuel 89.
  have hOrH01 : runTask p o 86 (.expr stH3
      (.binop s100 Ty.u32 .bitOr (.local s100 2 Ty.u32) (.local s100 3 Ty.u32))) =
      .ev (.ok (.scalar (.int false 32 (n0 ||| n1))) stH3) :=
    runTask_expr_binop p o 85 stH3 s100 Ty.u32 .bitOr
      (.local s100 2 Ty.u32) (.local s100 3 Ty.u32)
      (.scalar (.int false 32 n0)) (.scalar (.int false 32 n1))
      (.scalar (.int false 32 (n0 ||| n1))) (hLocal2 84) (hLocal3 84)
      (evalBin_bitOr_u32 n0 n1)
  have hOrH012 : runTask p o 87 (.expr stH3
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .bitOr (.local s100 2 Ty.u32) (.local s100 3 Ty.u32))
        (.local s100 4 Ty.u32))) =
      .ev (.ok (.scalar (.int false 32 (n0 ||| n1 ||| n2))) stH3) :=
    runTask_expr_binop p o 86 stH3 s100 Ty.u32 .bitOr
      (.binop s100 Ty.u32 .bitOr (.local s100 2 Ty.u32) (.local s100 3 Ty.u32))
      (.local s100 4 Ty.u32)
      (.scalar (.int false 32 (n0 ||| n1))) (.scalar (.int false 32 n2))
      (.scalar (.int false 32 (n0 ||| n1 ||| n2)))
      hOrH01 (hLocal4 85) (evalBin_bitOr_u32 _ _)
  have hOrHAll : runTask p o 88 (.expr stH3
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .bitOr
          (.binop s100 Ty.u32 .bitOr (.local s100 2 Ty.u32) (.local s100 3 Ty.u32))
          (.local s100 4 Ty.u32))
        (.local s100 5 Ty.u32))) =
      .ev (.ok (.scalar (.int false 32 (n0 ||| n1 ||| n2 ||| n3))) stH3) :=
    runTask_expr_binop p o 87 stH3 s100 Ty.u32 .bitOr
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .bitOr (.local s100 2 Ty.u32) (.local s100 3 Ty.u32))
        (.local s100 4 Ty.u32))
      (.local s100 5 Ty.u32)
      (.scalar (.int false 32 (n0 ||| n1 ||| n2)))
      (.scalar (.int false 32 n3))
      (.scalar (.int false 32 (n0 ||| n1 ||| n2 ||| n3)))
      hOrH012 (hLocal5 86) (evalBin_bitOr_u32 _ _)
  have hOkExpr : runTask p o 89 (.expr stH3
      (.binop s100 .bool .lt
        (.binop s100 Ty.u32 .bitOr
          (.binop s100 Ty.u32 .bitOr
            (.binop s100 Ty.u32 .bitOr (.local s100 2 Ty.u32) (.local s100 3 Ty.u32))
            (.local s100 4 Ty.u32))
          (.local s100 5 Ty.u32))
        (.intLit s100 Ty.u32 16))) =
      .ev (.ok (.scalar (.bool (hex4Ok b0 b1 b2 b3))) stH3) := by
    have h := runTask_expr_binop p o 88 stH3 s100 .bool .lt
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .bitOr
          (.binop s100 Ty.u32 .bitOr (.local s100 2 Ty.u32) (.local s100 3 Ty.u32))
          (.local s100 4 Ty.u32))
        (.local s100 5 Ty.u32))
      (.intLit s100 Ty.u32 16)
      (.scalar (.int false 32 (n0 ||| n1 ||| n2 ||| n3)))
      (.scalar (.int false 32 16))
      (.scalar (.bool (decide ((n0 ||| n1 ||| n2 ||| n3) < 16))))
      hOrHAll (runU32Lit p o stH3 87 16 (by decide)) (evalBin_lt_u32 _ 16)
    simpa [hex4Ok, n0, n1, n2, n3] using h
  -- Assemble args and struct return.
  have hArgsNil : runTask p o 89 (.args stH3 []) = .evArgs (.ok [] stH3) :=
    runTask_args_nil p o 88 stH3
  have hArgsOk : runTask p o 90 (.args stH3
      [Expr.binop s100 .bool .lt
        (Expr.binop s100 Ty.u32 .bitOr
          (Expr.binop s100 Ty.u32 .bitOr
            (Expr.binop s100 Ty.u32 .bitOr (Expr.local s100 2 Ty.u32) (Expr.local s100 3 Ty.u32))
            (Expr.local s100 4 Ty.u32))
          (Expr.local s100 5 Ty.u32))
        (Expr.intLit s100 Ty.u32 16)]) =
      .evArgs (.ok [.scalar (.bool (hex4Ok b0 b1 b2 b3))] stH3) :=
    runTask_args_cons p o 89 stH3 _
      [] (.scalar (.bool (hex4Ok b0 b1 b2 b3))) stH3 [] stH3 hOkExpr hArgsNil
  have hArgsBoth : runTask p o 91 (.args stH3
      [Expr.binop s100 Ty.u32 .bitOr
        (Expr.binop s100 Ty.u32 .bitOr
          (Expr.binop s100 Ty.u32 .bitOr
            (Expr.binop s100 Ty.u32 .shl (Expr.local s100 2 Ty.u32) (Expr.intLit s100 Ty.u32 12))
            (Expr.binop s100 Ty.u32 .shl (Expr.local s100 3 Ty.u32) (Expr.intLit s100 Ty.u32 8)))
          (Expr.binop s100 Ty.u32 .shl (Expr.local s100 4 Ty.u32) (Expr.intLit s100 Ty.u32 4)))
        (Expr.local s100 5 Ty.u32),
       Expr.binop s100 .bool .lt
        (Expr.binop s100 Ty.u32 .bitOr
          (Expr.binop s100 Ty.u32 .bitOr
            (Expr.binop s100 Ty.u32 .bitOr (Expr.local s100 2 Ty.u32) (Expr.local s100 3 Ty.u32))
            (Expr.local s100 4 Ty.u32))
          (Expr.local s100 5 Ty.u32))
        (Expr.intLit s100 Ty.u32 16)]) =
      .evArgs (.ok [.scalar (.int false 32 (hex4Cp b0 b1 b2 b3)),
        .scalar (.bool (hex4Ok b0 b1 b2 b3))] stH3) :=
    runTask_args_cons p o 90 stH3 _
      [_] (.scalar (.int false 32 (hex4Cp b0 b1 b2 b3))) stH3
      [.scalar (.bool (hex4Ok b0 b1 b2 b3))] stH3 hCpExpr hArgsOk
  let cpE : Expr :=
    .binop s100 Ty.u32 .bitOr
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .bitOr
          (.binop s100 Ty.u32 .shl (.local s100 2 Ty.u32) (.intLit s100 Ty.u32 12))
          (.binop s100 Ty.u32 .shl (.local s100 3 Ty.u32) (.intLit s100 Ty.u32 8)))
        (.binop s100 Ty.u32 .shl (.local s100 4 Ty.u32) (.intLit s100 Ty.u32 4)))
      (.local s100 5 Ty.u32)
  let okE : Expr :=
    .binop s100 .bool .lt
      (.binop s100 Ty.u32 .bitOr
        (.binop s100 Ty.u32 .bitOr
          (.binop s100 Ty.u32 .bitOr (.local s100 2 Ty.u32) (.local s100 3 Ty.u32))
          (.local s100 4 Ty.u32))
        (.local s100 5 Ty.u32))
      (.intLit s100 Ty.u32 16)
  let vStruct : Val :=
    .strct hex4Ty
      [("cp", .scalar (.int false 32 (hex4Cp b0 b1 b2 b3))),
       ("ok", .scalar (.bool (hex4Ok b0 b1 b2 b3)))]
  have hStruct : runTask p o 92 (.expr stH3
      (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)])) =
      .ev (.ok vStruct stH3) := by
    have h := runTask_expr_structLit p o 91 stH3 s100 hex4Ty
      [("cp", cpE), ("ok", okE)]
      [.scalar (.int false 32 (hex4Cp b0 b1 b2 b3)),
       .scalar (.bool (hex4Ok b0 b1 b2 b3))] stH3
      (by simpa [cpE, okE] using hArgsBoth)
    simpa [vStruct] using h
  have hRet : runTask p o 93 (.stmt stH3
      (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)]))) =
      .ex (.returned vStruct stH3) :=
    runTask_stmt_ret p o 92 stH3 s100
      (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)]) vStruct stH3 hStruct
  -- Declaration body proofs at fuel 94..98.
  have hDeclH3 : runTask p o 94 (.stmt stH2
      (.decl s100 .const 5 Ty.u32 (nibbleExpr mask3)
        (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)])))) =
      .ex (.returned vStruct stH3) :=
    runTask_stmt_decl p o 93 stH2 s100 .const 5 Ty.u32 (nibbleExpr mask3)
      (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)]))
      h3Val stH2 (.ex (.returned vStruct stH3)) hN3
      (by simpa [stH3] using hRet)
  have hDeclH2 : runTask p o 95 (.stmt stH1
      (.decl s100 .const 4 Ty.u32 (nibbleExpr mask2)
        (.decl s100 .const 5 Ty.u32 (nibbleExpr mask3)
          (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)]))))) =
      .ex (.returned vStruct stH3) :=
    runTask_stmt_decl p o 94 stH1 s100 .const 4 Ty.u32 (nibbleExpr mask2)
      (.decl s100 .const 5 Ty.u32 (nibbleExpr mask3)
        (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)])))
      h2Val stH1 (.ex (.returned vStruct stH3)) hN2
      (by simpa [stH2] using hDeclH3)
  have hDeclH1 : runTask p o 96 (.stmt stH0
      (.decl s100 .const 3 Ty.u32 (nibbleExpr mask1)
        (.decl s100 .const 4 Ty.u32 (nibbleExpr mask2)
          (.decl s100 .const 5 Ty.u32 (nibbleExpr mask3)
            (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)])))))) =
      .ex (.returned vStruct stH3) :=
    runTask_stmt_decl p o 95 stH0 s100 .const 3 Ty.u32 (nibbleExpr mask1)
      (.decl s100 .const 4 Ty.u32 (nibbleExpr mask2)
        (.decl s100 .const 5 Ty.u32 (nibbleExpr mask3)
          (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)]))))
      h1Val stH0 (.ex (.returned vStruct stH3)) hN1
      (by simpa [stH1] using hDeclH2)
  have hDeclH0 : runTask p o 97 (.stmt stW
      (.decl s100 .const 2 Ty.u32 (nibbleExpr mask0)
        (.decl s100 .const 3 Ty.u32 (nibbleExpr mask1)
          (.decl s100 .const 4 Ty.u32 (nibbleExpr mask2)
            (.decl s100 .const 5 Ty.u32 (nibbleExpr mask3)
              (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)]))))))) =
      .ex (.returned vStruct stH3) :=
    runTask_stmt_decl p o 96 stW s100 .const 2 Ty.u32 (nibbleExpr mask0)
      (.decl s100 .const 3 Ty.u32 (nibbleExpr mask1)
        (.decl s100 .const 4 Ty.u32 (nibbleExpr mask2)
          (.decl s100 .const 5 Ty.u32 (nibbleExpr mask3)
            (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)])))))
      h0Val stW (.ex (.returned vStruct stH3)) hN0
      (by simpa [stH0] using hDeclH1)
  have hDeclW : runTask p o 98 (.stmt stEntry
      (.decl s100 .const 1 Ty.u32
        (.deref s100 Ty.u32
          (.cast s100 .ascribe (.ptr true Ty.u32)
            (.cast s100 .ptrCast (.ptr true Ty.u32)
              (.local s100 0 (.manyPtr true Ty.u8)))))
        (.decl s100 .const 2 Ty.u32 (nibbleExpr mask0)
          (.decl s100 .const 3 Ty.u32 (nibbleExpr mask1)
            (.decl s100 .const 4 Ty.u32 (nibbleExpr mask2)
              (.decl s100 .const 5 Ty.u32 (nibbleExpr mask3)
                (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)])))))))) =
      .ex (.returned vStruct stH3) :=
    runTask_stmt_decl p o 97 stEntry s100 .const 1 Ty.u32
      (.deref s100 Ty.u32
        (.cast s100 .ascribe (.ptr true Ty.u32)
          (.cast s100 .ptrCast (.ptr true Ty.u32)
            (.local s100 0 (.manyPtr true Ty.u8)))))
      (.decl s100 .const 2 Ty.u32 (nibbleExpr mask0)
        (.decl s100 .const 3 Ty.u32 (nibbleExpr mask1)
          (.decl s100 .const 4 Ty.u32 (nibbleExpr mask2)
            (.decl s100 .const 5 Ty.u32 (nibbleExpr mask3)
              (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)]))))))
      wVal stEntry (.ex (.returned vStruct stH3)) hDeref
      (by simpa [stW] using hDeclH0)
  -- Wrap in block and call.
  have hBodyEq : hex4AtFunc.body =
      .decl s100 .const 1 Ty.u32
        (.deref s100 Ty.u32
          (.cast s100 .ascribe (.ptr true Ty.u32)
            (.cast s100 .ptrCast (.ptr true Ty.u32)
              (.local s100 0 (.manyPtr true Ty.u8)))))
        (.decl s100 .const 2 Ty.u32 (nibbleExpr mask0)
          (.decl s100 .const 3 Ty.u32 (nibbleExpr mask1)
            (.decl s100 .const 4 Ty.u32 (nibbleExpr mask2)
              (.decl s100 .const 5 Ty.u32 (nibbleExpr mask3)
                (.ret s100 (.structLit s100 hex4Ty [("cp", cpE), ("ok", okE)])))))) := rfl
  have hBlock : runTask p o 99
      (.stmt stEntry (Stmt.block hex4AtFunc.span hex4AtFunc.body)) =
      .ex (.returned vStruct stH3) := by
    have hbody' : runTask p o 98
        (.stmt { stEntry with defers := [] } hex4AtFunc.body) =
        .ex (.returned vStruct stH3) := by
      rw [hBodyEq]
      simpa [stEntry] using hDeclW
    have hdef : stH3.defers = [] := rfl
    have h := runTask_stmt_block_returned p o 97 stEntry
      hex4AtFunc.span hex4AtFunc.body vStruct stH3 hbody' hdef
    simpa [stEntry] using h
  have hCall : runTask p o 100 (.call 0 [hexArgVal] st0) =
      .run (.ok vStruct { stEntry with env := st0.env, defers := st0.defers }) := by
    have hfunc : p.func? 0 = some hex4AtFunc := by
      simp [p, hex4AtProgram, hex4AtFunc, Program.func?]
    have hlen : [hexArgVal].length = hex4AtFunc.params.length := by
      simp [hex4AtFunc]
    have hty : vStruct.hasTy hex4AtFunc.ret = true := by
      simp [vStruct, hex4Ty, hex4AtFunc, Val.hasTy, Val.ty?, ty_beq_self]
    exact runTask_call_returned p o 99 0 [hexArgVal] st0 hex4AtFunc vStruct stH3
      hfunc hlen (by simpa [stEntry] using hBlock) hty
  refine ⟨vStruct,
    { stEntry with env := st0.env, defers := st0.defers }, ?_, rfl⟩
  have hentry : hex4AtProgram.entry = 0 := rfl
  have hCall' : call hex4AtProgram ExternOracle.never 100 hex4AtProgram.entry
      [hexArgVal] (hexStartState b0 b1 b2 b3) =
      .ok vStruct { stEntry with env := st0.env, defers := st0.defers } := by
    have h := hCall
    have h' : runTask hex4AtProgram ExternOracle.never 100
        (.call hex4AtProgram.entry [hexArgVal] (hexStartState b0 b1 b2 b3)) =
        .run (.ok vStruct { stEntry with env := st0.env, defers := st0.defers }) := by
      simpa [p, o, st0, f, hentry] using h
    simp only [call]
    rw [h']
    rfl
  simpa using hCall'

end Zjson.Theory.ZigSubset.SourceClosure
