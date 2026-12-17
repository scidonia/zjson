/-
The source denotation of the shipped `sink.neLit` slice
(`python/src/zigolean_sink.zig:362-384`): the source encoder produces
`neLitProgram` from the exact slice, and the program runs the padded fast-path
word compare followed by the byte loop that writes the differing offset through
`ei: *u64`.  The denotation is stated for a document buffer of eight
initialized bytes and a separate eight-byte `ei` target, with `ln < 8` so the
`@intCast` to `u6` and the shifting stay in range.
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

/-! ## Source model -/

/-- The little-endian eight-byte word read at `q` by the fast path. -/
def neLitWordAux (qbytes : Nat → UInt8) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      Nat.shiftLeft (qbytes k).toNat (8 * k) + neLitWordAux qbytes k

def neLitWord (qbytes : Nat → UInt8) : Nat := neLitWordAux qbytes 8

/-- The low-`ln`-byte mask for `ln < 8`. -/
def neLitMask (ln : Nat) : Nat := 2 ^ (8 * ln) - 1

/-- The byte loop, with fuel `k` counting the remaining bytes before `ln`. -/
def neLitLoopAux (qbytes : Nat → UInt8) (n lit ln : Nat) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, i =>
      if i < ln then
        if i ≥ n then some i
        else if (qbytes i).toNat ≠ (lit / 2 ^ (8 * i)) % 256 then some i
        else neLitLoopAux qbytes n lit ln k (i + 1)
      else none

/-- The byte loop: `some w` means the loop writes `w` to `ei` and returns
false; `none` means every byte matched and the loop exits normally at `ln`. -/
def neLitLoopOutcome (qbytes : Nat → UInt8) (n lit ln : Nat) (i : Nat) :
    Option Nat :=
  neLitLoopAux qbytes n lit ln (ln - i) i

/-- The source-level result of `neLit`: whether the literal matched and, on a
false return, the offset written to `ei`. -/
def neLitModel (qbytes : Nat → UInt8) (n lit ln : Nat) : Bool × Option Nat :=
  if n = ln ∧ (neLitWord qbytes &&& neLitMask ln) = lit then (true, none)
  else
    match neLitLoopOutcome qbytes n lit ln 0 with
    | some w => (false, some w)
    | none => if n = ln then (true, none) else (false, some ln)

/-! ## Concrete starting state -/

/-- Eight initialized document bytes at allocation 0. -/
def neLitQAlloc (qbytes : Nat → UInt8) : Alloc :=
  { extent := 8
    bytes := fun j => if j < 8 then qbytes j else 0
    init := fun j => decide (j < 8) }

def neLitQPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

def neLitWordPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u64, isConst := true, many := false }

def neLitEiPtr : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u64, isConst := false, many := false }

def neLitStartHeap (qbytes : Nat → UInt8) : Heap :=
  (Heap.empty.setAlloc 0 (neLitQAlloc qbytes)).setAlloc 1 (Alloc.empty 8)

def neLitHeapWith (qbytes : Nat → UInt8) (w : Nat) : Heap :=
  Ptr.storeLoop (neLitStartHeap qbytes) 1 0 w 8 0

def neLitStartState (qbytes : Nat → UInt8) : State :=
  { initialState with heap := neLitStartHeap qbytes }

def neLitQVal : Val := .manyPtr neLitQPtr Ty.u8
def neLitEiVal : Val := .singlePtr neLitEiPtr Ty.u64

/-! ## Heap and pointer facts -/

private theorem neLitStartHeap_lookup0 (qbytes : Nat → UInt8) :
    (neLitStartHeap qbytes).lookup 0 = some (neLitQAlloc qbytes) := by
  simp [neLitStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem neLitStartHeap_lookup1 (qbytes : Nat → UInt8) :
    (neLitStartHeap qbytes).lookup 1 = some (Alloc.empty 8) := by
  simp [neLitStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem neLitBytesNat_aux (qbytes : Nat → UInt8) :
    ∀ k, k ≤ 8 →
      Ptr.bytesNat (neLitQAlloc qbytes) 0 k = neLitWordAux qbytes k
  | 0, _ => by simp [Ptr.bytesNat, neLitWordAux]
  | k + 1, hk => by
      have hk8 : k < 8 := by omega
      have hbyte : (neLitQAlloc qbytes).bytes k = qbytes k := by
        simp [neLitQAlloc, hk8]
      simp [Ptr.bytesNat, neLitWordAux, hbyte,
        neLitBytesNat_aux qbytes k (by omega)]

private theorem neLitBytesNat_word (qbytes : Nat → UInt8) :
    Ptr.bytesNat (neLitQAlloc qbytes) 0 8 = neLitWord qbytes := by
  simpa [neLitWord] using neLitBytesNat_aux qbytes 8 (by omega)

private theorem bytesNat_lt (a : Alloc) (base n : Nat) :
    Ptr.bytesNat a base n < 2 ^ (8 * n) := by
  induction n with
  | zero => simp [Ptr.bytesNat]
  | succ n ih =>
      have hB : (a.bytes (base + n)).toNat < 2 ^ 8 := by
        have h := (a.bytes (base + n)).toNat_lt
        simpa using h
      have hP : 0 < 2 ^ (8 * n) := Nat.pow_pos (by decide)
      have hshift : Nat.shiftLeft (a.bytes (base + n)).toNat (8 * n) =
          (a.bytes (base + n)).toNat * 2 ^ (8 * n) :=
        Nat.shiftLeft_eq _ _
      have hsum : Nat.shiftLeft (a.bytes (base + n)).toNat (8 * n) +
          Ptr.bytesNat a base n < 2 ^ (8 * (n + 1)) := by
        rw [hshift]
        have hpow : 2 ^ (8 * (n + 1)) = 2 ^ 8 * 2 ^ (8 * n) := by
          rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
        rw [hpow]
        have h1 : (a.bytes (base + n)).toNat * 2 ^ (8 * n) ≤
            255 * 2 ^ (8 * n) := by
          exact Nat.mul_le_mul_right _ (by omega)
        have h2 : Ptr.bytesNat a base n < 2 ^ (8 * n) := ih
        have h3 : 255 * 2 ^ (8 * n) + Ptr.bytesNat a base n <
            255 * 2 ^ (8 * n) + 2 ^ (8 * n) :=
          Nat.add_lt_add_left h2 _
        have h4 : 255 * 2 ^ (8 * n) + 2 ^ (8 * n) = 2 ^ 8 * 2 ^ (8 * n) := by
          rw [show (2 : Nat) ^ 8 = 256 by decide]
          omega
        have hle : (a.bytes (base + n)).toNat * 2 ^ (8 * n) +
            Ptr.bytesNat a base n ≤
            255 * 2 ^ (8 * n) + Ptr.bytesNat a base n :=
          Nat.add_le_add_right h1 _
        have hlt := Nat.lt_of_le_of_lt hle h3
        rw [h4] at hlt
        exact hlt
      simpa [Ptr.bytesNat] using hsum

private theorem neLitWord_lt (qbytes : Nat → UInt8) :
    neLitWord qbytes < 2 ^ 64 := by
  rw [← neLitBytesNat_word qbytes]
  have h := bytesNat_lt (neLitQAlloc qbytes) 0 8
  simpa using h

private theorem neLitQAlloc_uninit (qbytes : Nat → UInt8) :
    Ptr.uninit? (neLitQAlloc qbytes) 0 8 = none := by
  have hall : ∀ k, k ≤ 8 →
      Ptr.uninit? (neLitQAlloc qbytes) 0 k = none := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hklt : k < 8 := by omega
        have hread : (neLitQAlloc qbytes).readable (0 + k) = true := by
          simp [neLitQAlloc, Alloc.readable, Alloc.inBounds, hklt]
        have hunit : Ptr.uninit? (neLitQAlloc qbytes) 0 (k + 1) =
            if (neLitQAlloc qbytes).readable (0 + k) then
              Ptr.uninit? (neLitQAlloc qbytes) 0 k
            else some .uninitializedRead := rfl
        rw [hunit, if_pos hread]
        exact ih (by omega)
  exact hall 8 (by omega)

private theorem neLitQPtr_readByte (qbytes : Nat → UInt8) (i : Nat)
    (hi : i < 8) :
    PtrOps.readVal? neLitQPtr Ty.u8 (neLitStartHeap qbytes) i =
      .ok (.scalar (.int false 8 (qbytes i).toNat)) := by
  have hlook := neLitStartHeap_lookup0 qbytes
  have hptrBytes : neLitQPtr.elem.bytes = 1 := rfl
  have hsize : Ty.u8.byteSize? = some 1 := rfl
  have hun : Ptr.uninit? (neLitQAlloc qbytes) i 1 = none := by
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, neLitQAlloc, hi]
  have hle : i + 1 ≤ (neLitQAlloc qbytes).extent := by
    simp [neLitQAlloc]
    omega
  have hfault : Ptr.readFault? neLitQPtr (neLitStartHeap qbytes) i = none := by
    unfold Ptr.readFault?
    simp only [neLitQPtr, hlook, Core.Ty.bytes_u8, Nat.zero_add, Nat.mul_one]
    have hd : decide (i + 1 ≤ (neLitQAlloc qbytes).extent) = true :=
      decide_eq_true hle
    rw [if_pos hd]
    exact hun
  have hbytes : Ptr.bytesNat (neLitQAlloc qbytes) (0 + i * 1) 1 =
      (qbytes i).toNat := by
    have hidx : 0 + i * 1 = i := by omega
    rw [hidx]
    simp [Ptr.bytesNat, neLitQAlloc, hi]
  have hbytes' : Ptr.bytesNat (neLitQAlloc qbytes) i 1 =
      (qbytes i).toNat := by
    simpa using hbytes
  have hread : Ptr.read? neLitQPtr (neLitStartHeap qbytes) i =
      .ok (qbytes i).toNat := by
    unfold Ptr.read?
    rw [hfault]
    simp [hlook, neLitQPtr, hbytes']
  have hval : Val.ofIntAt? Ty.u8 (qbytes i).toNat =
      some (.scalar (.int false 8 (qbytes i).toNat)) := by
    have hlt := (qbytes i).toNat_lt
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  simp [PtrOps.readVal?, hsize, hptrBytes, hread, hval]

private theorem neLitWordPtr_read (qbytes : Nat → UInt8) :
    PtrOps.readVal? neLitWordPtr Ty.u64 (neLitStartHeap qbytes) 0 =
      .ok (.scalar (.int false 64 (neLitWord qbytes))) := by
  have hlook := neLitStartHeap_lookup0 qbytes
  have hptrBytes : neLitWordPtr.elem.bytes = 8 := rfl
  have hsize : Ty.u64.byteSize? = some 8 := rfl
  have hun : Ptr.uninit? (neLitQAlloc qbytes) 0 8 = none :=
    neLitQAlloc_uninit qbytes
  have hle : 8 ≤ (neLitQAlloc qbytes).extent := by
    simp [neLitQAlloc]
  have hfault : Ptr.readFault? neLitWordPtr (neLitStartHeap qbytes) 0 = none := by
    unfold Ptr.readFault?
    simp only [neLitWordPtr, hlook, Core.Ty.bytes_u64, Nat.zero_add, Nat.mul_zero, Nat.zero_mul]
    have hle8 : 8 ≤ (neLitQAlloc qbytes).extent := hle
    have hd : decide (8 ≤ (neLitQAlloc qbytes).extent) = true :=
      decide_eq_true hle8
    rw [if_pos hd]
    exact hun
  have hbytes : Ptr.bytesNat (neLitQAlloc qbytes) (0 + 0 * 8) 8 =
      neLitWord qbytes := by
    simpa using neLitBytesNat_word qbytes
  have hbytes' : Ptr.bytesNat (neLitQAlloc qbytes) 0 8 =
      neLitWord qbytes := by
    simpa using hbytes
  have hread : Ptr.read? neLitWordPtr (neLitStartHeap qbytes) 0 =
      .ok (neLitWord qbytes) := by
    unfold Ptr.read?
    rw [hfault]
    simp [hlook, neLitWordPtr, hbytes']
  have hval : Val.ofIntAt? Ty.u64 (neLitWord qbytes) =
      some (.scalar (.int false 64 (neLitWord qbytes))) := by
    have hlt := neLitWord_lt qbytes
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  simp [PtrOps.readVal?, hsize, hptrBytes, hread, hval]

private theorem neLitWordPtr_readElem (qbytes : Nat → UInt8) :
    PtrOps.readElem? neLitWordPtr Ty.u64 (neLitStartHeap qbytes) =
      .ok (.scalar (.int false 64 (neLitWord qbytes))) := by
  simp [PtrOps.readElem?, neLitWordPtr_read]

private theorem neLitEi_write (qbytes : Nat → UInt8) (w : Nat)
    (hw : w < 2 ^ 64) :
    PtrOps.writeVal? neLitEiPtr Ty.u64 (neLitStartHeap qbytes) 0
        (.scalar (.int false 64 w)) =
      .ok (neLitHeapWith qbytes w) := by
  have hlook := neLitStartHeap_lookup1 qbytes
  have hptrBytes : neLitEiPtr.elem.bytes = 8 := rfl
  have hsize : Ty.u64.byteSize? = some 8 := rfl
  have hmax : Ty.u64.maxValue? = some (2 ^ 64 - 1) := by
    simp [Ty.maxValue?]
  have hle : w ≤ 2 ^ 64 - 1 := by omega
  have hext : (Alloc.empty 8).extent = 8 := rfl
  have hfault : Ptr.writeFault? neLitEiPtr (neLitStartHeap qbytes) 0 = none := by
    simp [Ptr.writeFault?, neLitEiPtr, hlook, hext, Alloc.empty]
  have hwrite : Ptr.write? neLitEiPtr (neLitStartHeap qbytes) 0 w =
      .ok (neLitHeapWith qbytes w) := by
    unfold Ptr.write?
    rw [hfault]
    simp [neLitHeapWith, neLitEiPtr]
  simp [PtrOps.writeVal?, Val.asNat?, hsize, hptrBytes, hmax, hle, hwrite]

/-! ## Pure expression evaluation -/

private def exprDepth : Expr → Nat
  | .binop _ _ _ a b => 1 + max (exprDepth a) (exprDepth b)
  | .cast _ _ _ a => 1 + exprDepth a
  | .index _ _ a b => 1 + max (exprDepth a) (exprDepth b)
  | .deref _ _ a => 1 + exprDepth a
  | _ => 1

private def evalNeExpr (p : Program) (st : State) : Expr → Option (Val × State)
  | .boolLit _ b => some (.scalar (.bool b), st)
  | .intLit _ t n => (Val.ofIntAt? t n).map (fun v => (v, st))
  | .local _ x _ =>
      match Env.lookup st.env x with
      | some b => some (b.val, st)
      | none => none
  | .binop _ _ op a b =>
      match evalNeExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalNeExpr p st1 b with
          | none => none
          | some (vb, st2) =>
              match evalBin op va vb with
              | .ok v => some (v, st2)
              | .error _ => none
  | .cast _ k t a =>
      match evalNeExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalCast k t va with
          | .ok v => some (v, st1)
          | .error _ => none
  | .index _ _ base idx =>
      match evalNeExpr p st base with
      | none => none
      | some (vb, st1) =>
          match evalNeExpr p st1 idx with
          | none => none
          | some (vi, st2) =>
              match evalIndex st2.heap vb vi with
              | .ok v => some (v, st2)
              | .error _ => none
  | .deref _ _ a =>
      match evalNeExpr p st a with
      | none => none
      | some (va, st1) =>
          match va with
          | .singlePtr d elem =>
              match PtrOps.readElem? d elem st1.heap with
              | .ok v => some (v, st1)
              | .error _ => none
          | .manyPtr d elem =>
              match PtrOps.readElem? d elem st1.heap with
              | .ok v => some (v, st1)
              | .error _ => none
          | _ => none
  | _ => none

private def evalNeExpr_state_aux (p : Program) (e : Expr) :
    ∀ (st : State) (v : Val) (st' : State),
      evalNeExpr p st e = some (v, st') → st' = st :=
  match e with
  | .unitLit _ => by
      intro st v st' h
      simp [evalNeExpr] at h
  | .boolLit _ _ => by
      intro st v st' h
      simp only [evalNeExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .intLit _ t n => by
      intro st v st' h
      simp only [evalNeExpr] at h
      cases hv : Val.ofIntAt? t n with
      | none => simp [hv] at h
      | some x =>
          simp only [hv, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .local _ x _ => by
      intro st v st' h
      simp only [evalNeExpr] at h
      cases hl : Env.lookup st.env x with
      | none => simp [hl] at h
      | some b =>
          simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .binop _ _ op a b => by
      intro st v st' h
      simp only [evalNeExpr] at h
      cases ha : evalNeExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hb : evalNeExpr p st1 b with
          | none => simp [hb] at h
          | some rb =>
              obtain ⟨vb, st2⟩ := rb
              simp only [hb] at h
              cases ho : evalBin op va vb with
              | error f => simp [ho] at h
              | ok v0 =>
                  simp only [ho, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalNeExpr_state_aux p b st1 vb st2 hb).trans
                    (evalNeExpr_state_aux p a st va st1 ha)
  | .cast _ k t a => by
      intro st v st' h
      simp only [evalNeExpr] at h
      cases ha : evalNeExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hc : evalCast k t va with
          | error f => simp [hc] at h
          | ok v0 =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact evalNeExpr_state_aux p a st va st1 ha
  | .index _ _ base idx => by
      intro st v st' h
      simp only [evalNeExpr] at h
      cases hbase : evalNeExpr p st base with
      | none => simp [hbase] at h
      | some rb =>
          obtain ⟨vb, st1⟩ := rb
          simp only [hbase] at h
          cases hidx : evalNeExpr p st1 idx with
          | none => simp [hidx] at h
          | some ri =>
              obtain ⟨vi, st2⟩ := ri
              simp only [hidx] at h
              cases hev : evalIndex st2.heap vb vi with
              | error f => simp [hev] at h
              | ok v0 =>
                  simp only [hev, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalNeExpr_state_aux p idx st1 vi st2 hidx).trans
                    (evalNeExpr_state_aux p base st vb st1 hbase)
  | .deref _ _ a => by
      intro st v st' h
      simp only [evalNeExpr] at h
      cases ha : evalNeExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases va with
          | singlePtr d elem =>
              cases hr : PtrOps.readElem? d elem st1.heap with
              | error f => simp [evalNeExpr, ha, hr] at h
              | ok v0 =>
                  simp only [evalNeExpr, ha, hr, Option.some.injEq,
                    Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact evalNeExpr_state_aux p a st (.singlePtr d elem) st1 ha
          | manyPtr d elem =>
              cases hr : PtrOps.readElem? d elem st1.heap with
              | error f => simp [evalNeExpr, ha, hr] at h
              | ok v0 =>
                  simp only [evalNeExpr, ha, hr, Option.some.injEq,
                    Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact evalNeExpr_state_aux p a st (.manyPtr d elem) st1 ha
          | _ => simp [evalNeExpr, ha] at h
  | .f64Lit _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .strLit _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .errLit _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .nullLit _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .undefinedLit _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .unop _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .len _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .subslice _ _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .field _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .unwrapOpt _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .orelseE _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .catchE _ _ _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .tryE _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .switchE _ _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .ifE _ _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .call _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .callExtern _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .callIndirect _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .builtin _ _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .typeRef _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .structLit _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .arrayLit _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .addrOf _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .comptimeConst _ _ _ => by intro st v st' h; simp [evalNeExpr] at h
  | .tableConst _ _ _ => by intro st v st' h; simp [evalNeExpr] at h

private theorem evalNeExpr_state (p : Program) (st st' : State) (e : Expr) (v : Val)
    (h : evalNeExpr p st e = some (v, st')) : st' = st :=
  evalNeExpr_state_aux p e st v st' h

private theorem runTask_expr_eval (p : Program) (o : ExternOracle) :
    ∀ (fuel : Nat) (e : Expr) (st : State) (v : Val) (st' : State),
      exprDepth e ≤ fuel →
      evalNeExpr p st e = some (v, st') →
      runTask p o fuel (.expr st e) = .ev (.ok v st') := by
  intro fuel
  induction fuel with
  | zero =>
      intro e st v st' hd he
      have hpos : 0 < exprDepth e := by
        cases e <;> dsimp [exprDepth] <;> omega
      omega
  | succ F ih =>
      intro e st v st' hd he
      cases e with
      | boolLit s b =>
          simp only [evalNeExpr, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [runTask.eq_def]
      | intLit s t n =>
          simp only [evalNeExpr] at he
          cases hv : Val.ofIntAt? t n with
          | none => simp [hv] at he
          | some x =>
              simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
              simp [hv]
      | «local» s x t =>
          simp only [evalNeExpr] at he
          cases hl : Env.lookup st.env x with
          | none => simp [hl] at he
          | some b =>
              simp only [hl, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
              simp [hl]
      | binop s ty op a b =>
          simp only [exprDepth] at hd
          have hmax : max (exprDepth a) (exprDepth b) ≤ F := by omega
          have hda : exprDepth a ≤ F :=
            Nat.le_trans (Nat.le_max_left _ _) hmax
          have hdb : exprDepth b ≤ F :=
            Nat.le_trans (Nat.le_max_right _ _) hmax
          simp only [evalNeExpr] at he
          cases ha : evalNeExpr p st a with
          | none => simp [ha] at he
          | some ra =>
              obtain ⟨va, st1⟩ := ra
              simp only [ha] at he
              cases hb : evalNeExpr p st1 b with
              | none => simp [hb] at he
              | some rb =>
                  obtain ⟨vb, st2⟩ := rb
                  simp only [hb] at he
                  cases ho : evalBin op va vb with
                  | error f => simp [ho] at he
                  | ok v0 =>
                      simp only [ho, Option.some.injEq, Prod.mk.injEq] at he
                      obtain ⟨rfl, rfl⟩ := he
                      have hst1 : st1 = st := evalNeExpr_state p st st1 a va ha
                      have hst2 : st2 = st1 := evalNeExpr_state p st1 st2 b vb hb
                      subst st1
                      subst st2
                      have hRa := ih a st va st hda ha
                      have hRb := ih b st vb st hdb hb
                      exact runTask_expr_binop p o F st s ty op a b va vb v0
                        hRa hRb ho
      | cast s k t a =>
          simp only [exprDepth] at hd
          have hda : exprDepth a ≤ F := by omega
          simp only [evalNeExpr] at he
          cases ha : evalNeExpr p st a with
          | none => simp [ha] at he
          | some ra =>
              obtain ⟨va, st1⟩ := ra
              simp only [ha] at he
              cases hc : evalCast k t va with
              | error f => simp [hc] at he
              | ok v0 =>
                  simp only [hc, Option.some.injEq, Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  have hRa := ih a st va st1 hda ha
                  rw [runTask.eq_def]
                  simp [evalThen, TaskRes.asEval, hRa, hc]
      | index s ty base idx =>
          simp only [exprDepth] at hd
          have hmax : max (exprDepth base) (exprDepth idx) ≤ F := by omega
          have hdb : exprDepth base ≤ F :=
            Nat.le_trans (Nat.le_max_left _ _) hmax
          have hdi : exprDepth idx ≤ F :=
            Nat.le_trans (Nat.le_max_right _ _) hmax
          simp only [evalNeExpr] at he
          cases hb : evalNeExpr p st base with
          | none => simp [hb] at he
          | some rb =>
              obtain ⟨vb, st1⟩ := rb
              simp only [hb] at he
              cases hi : evalNeExpr p st1 idx with
              | none => simp [hi] at he
              | some ri =>
                  obtain ⟨vi, st2⟩ := ri
                  simp only [hi] at he
                  cases hev : evalIndex st2.heap vb vi with
                  | error f => simp [hev] at he
                  | ok v0 =>
                      simp only [hev, Option.some.injEq, Prod.mk.injEq] at he
                      obtain ⟨rfl, rfl⟩ := he
                      have hRb := ih base st vb st1 hdb hb
                      have hRi := ih idx st1 vi st2 hdi hi
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRb, hRi, hev]
      | deref s ty a =>
          simp only [exprDepth] at hd
          have hda : exprDepth a ≤ F := by omega
          simp only [evalNeExpr] at he
          cases ha : evalNeExpr p st a with
          | none => simp [ha] at he
          | some ra =>
              obtain ⟨va, st1⟩ := ra
              simp only [ha] at he
              cases va with
              | singlePtr d elem =>
                  cases hr : PtrOps.readElem? d elem st1.heap with
                  | error f => simp [hr] at he
                  | ok v0 =>
                      simp only [hr, Option.some.injEq, Prod.mk.injEq] at he
                      obtain ⟨rfl, rfl⟩ := he
                      have hRa := ih a st (.singlePtr d elem) st1 hda ha
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRa, hr, liftAccessExcept]
              | manyPtr d elem =>
                  cases hr : PtrOps.readElem? d elem st1.heap with
                  | error f => simp [hr] at he
                  | ok v0 =>
                      simp only [hr, Option.some.injEq, Prod.mk.injEq] at he
                      obtain ⟨rfl, rfl⟩ := he
                      have hRa := ih a st (.manyPtr d elem) st1 hda ha
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRa, hr, liftAccessExcept]
              | _ => simp at he
      | f64Lit s bits => simp [evalNeExpr] at he
      | strLit s str => simp [evalNeExpr] at he
      | errLit s t n => simp [evalNeExpr] at he
      | nullLit s t => simp [evalNeExpr] at he
      | undefinedLit s t => simp [evalNeExpr] at he
      | unop s t op a => simp [evalNeExpr] at he
      | len s a => simp [evalNeExpr] at he
      | subslice s t a lo hi => simp [evalNeExpr] at he
      | field s t a name => simp [evalNeExpr] at he
      | unwrapOpt s t a => simp [evalNeExpr] at he
      | orelseE s t a d => simp [evalNeExpr] at he
      | catchE s t errs a x d => simp [evalNeExpr] at he
      | tryE s t errs a => simp [evalNeExpr] at he
      | switchE s t scrut arms dflt => simp [evalNeExpr] at he
      | call s fid t args => simp [evalNeExpr] at he
      | callExtern s fid t args => simp [evalNeExpr] at he
      | callIndirect s t callee args => simp [evalNeExpr] at he
      | builtin s t b args => simp [evalNeExpr] at he
      | typeRef s ref => simp [evalNeExpr] at he
      | structLit s t fields => simp [evalNeExpr] at he
      | arrayLit s t elems => simp [evalNeExpr] at he
      | addrOf s t a => simp [evalNeExpr] at he
      | comptimeConst s t name => simp [evalNeExpr] at he
      | tableConst s t name => simp [evalNeExpr] at he
      | ifE s t cond thenE elseE => simp [evalNeExpr] at he
      | unitLit s => simp [evalNeExpr] at he

private theorem nat_beq_eq_decide (a b : Nat) : (a == b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    have hrefl : (a == a) = true := by simp
    rw [hrefl]
    simp
  · have hfalse : (a == b) = false := by
      cases hb : (a == b) with
      | false => rfl
      | true => exact absurd ((beq_iff_eq).mp hb) h
    rw [hfalse, decide_eq_false h]

private theorem val_int_eq_decide (w x y : Nat) :
    (Val.scalar (.int false w x) == Val.scalar (.int false w y)) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h
    have hrefl : (Val.scalar (.int false w x) == Val.scalar (.int false w x)) = true :=
      Val.eq_refl _
    rw [hrefl]
    simp
  · have hvalne : Val.scalar (.int false w x) ≠ Val.scalar (.int false w y) := by
      intro hq
      injection hq with hsv
      injection hsv with _ _ hxy
      exact h hxy
    have hfalse : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) = false := by
      cases hb : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) with
      | false => rfl
      | true => exact absurd (Val.eq_sound hb) hvalne
    rw [hfalse, decide_eq_false h]

private theorem val_int_ne_decide (w x y : Nat) :
    (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      decide (x ≠ y) := by
  have h : (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      !(Val.scalar (.int false w x) == Val.scalar (.int false w y)) := rfl
  rw [h, val_int_eq_decide]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hd : decide (x = y) = false := decide_eq_false hxy
    have hdn : decide (x ≠ y) = true := decide_eq_true hxy
    rw [hd, hdn]; rfl

@[simp] private theorem evalBin_eq_u (w a b : Nat) :
    evalBin .eq (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a = b)))) := by
  simp [evalBin, val_int_eq_decide]

@[simp] private theorem evalBin_ne_u (w a b : Nat) :
    evalBin .ne (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a ≠ b)))) := by
  simp [evalBin, val_int_ne_decide]

@[simp] private theorem evalBin_ge_u (w a b : Nat) :
    evalBin .ge (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (b ≤ a)))) := by
  simp [evalBin, Val.asNat?]

@[simp] private theorem evalBin_lt_u (w a b : Nat) :
    evalBin .lt (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a < b)))) := by
  simp [evalBin, Val.asNat?]

@[simp] private theorem evalBin_bitAnd_u (w a b : Nat) :
    evalBin .bitAnd (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.int false w (a &&& b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_shl_mixed (w w2 m n : Nat) (hn : n < w) :
    evalBin .shl (.scalar (.int false w m)) (.scalar (.int false w2 n)) =
      .ok (.scalar (.int false w ((m * 2 ^ n) % 2 ^ w))) := by
  simp [evalBin, Val.ty?, Val.asNat?, hn]

private theorem evalBin_shr_mixed (w w2 m n : Nat) (hn : n < w) :
    evalBin .shr (.scalar (.int false w m)) (.scalar (.int false w2 n)) =
      .ok (.scalar (.int false w (m / 2 ^ n))) := by
  simp [evalBin, Val.ty?, Val.asNat?, hn]

private theorem evalBin_mul_u (w m n : Nat) (h : m * n < 2 ^ w) :
    evalBin .mul (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m * n))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem evalBin_sub_u (w m n : Nat) (hm : m < 2 ^ w) (hn : n ≤ m) :
    evalBin .sub (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m - n))) := by
  have hlt : m - n < 2 ^ w := by omega
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hn, hlt]

private theorem evalCast_ascribe_u64_u64 (x : Nat) (hx : x < 2 ^ 64) :
    evalCast .ascribe Ty.u64 (.scalar (.int false 64 x)) =
      .ok (.scalar (.int false 64 x)) := by
  simp [evalCast, Ty.u64, hx]

private theorem evalCast_ascribe_u64_u32 (x : Nat) (hx : x < 2 ^ 64) :
    evalCast .ascribe Ty.u64 (.scalar (.int false 32 x)) =
      .ok (.scalar (.int false 64 x)) := by
  simp [evalCast, Ty.u64, hx]

private theorem evalCast_ascribe_u64_u6 (x : Nat) (hx : x < 2 ^ 64) :
    evalCast .ascribe Ty.u64 (.scalar (.int false 6 x)) =
      .ok (.scalar (.int false 64 x)) := by
  simp [evalCast, Ty.u64, hx]

private theorem evalCast_ascribe_u6_u6 (x : Nat) (hx : x < 2 ^ 6) :
    evalCast .ascribe (Ty.int false 6) (.scalar (.int false 6 x)) =
      .ok (.scalar (.int false 6 x)) := by
  simp [evalCast, hx]

private theorem evalCast_ascribe_u8_u8 (x : Nat) (hx : x < 2 ^ 8) :
    evalCast .ascribe Ty.u8 (.scalar (.int false 8 x)) =
      .ok (.scalar (.int false 8 x)) := by
  simp [evalCast, Ty.u8, hx]

private theorem evalCast_ptrCast_word :
    evalCast .ptrCast (.ptr true Ty.u64) (.manyPtr neLitQPtr Ty.u8) =
      .ok (.singlePtr neLitWordPtr Ty.u64) := by
  simp [evalCast, Ty.toCoreTy?, neLitQPtr, neLitWordPtr, Val.ty?]

private theorem evalCast_ascribe_wordPtr :
    evalCast .ascribe (.ptr true Ty.u64) (.singlePtr neLitWordPtr Ty.u64) =
      .ok (.singlePtr neLitWordPtr Ty.u64) := by
  simp [evalCast, Val.hasTy, Val.ty?, neLitWordPtr, ty_beq_self]

private theorem evalCast_intCast_u6_u32 (x : Nat) (hx : x < 2 ^ 6) :
    evalCast .intCast (Ty.int false 6) (.scalar (.int false 32 x)) =
      .ok (.scalar (.int false 6 x)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hx]

private theorem evalCast_intCast_usize_u32 (x : Nat) (hx : x < 2 ^ 32) :
    evalCast .intCast Ty.usize (.scalar (.int false 32 x)) =
      .ok (.scalar (.int false 64 x)) := by
  have hx64 : x < 2 ^ 64 := by omega
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hx64]

private theorem evalCast_truncate_u8_u64 (x : Nat) :
    evalCast .truncate Ty.u8 (.scalar (.int false 64 x)) =
      .ok (.scalar (.int false 8 (x % 2 ^ 8))) := by
  have hmod : x % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt x (by decide)
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.u8, hmod]

/-! ## Named program pieces and expression evaluation -/

private abbrev s100 : Span := ⟨0, 100⟩

private def neLitQTy : Ty := .manyPtr true Ty.u8
private def neLitEiTy : Ty := .ptr false Ty.u64
private def neLitU6 : Ty := Ty.int false 6

private def neLitQExpr : Expr := .local s100 0 neLitQTy
private def neLitNExpr : Expr := .local s100 1 Ty.u64
private def neLitLitExpr : Expr := .local s100 2 Ty.u64
private def neLitLnExpr : Expr := .local s100 3 Ty.u32
private def neLitEiExpr : Expr := .local s100 4 neLitEiTy
private def neLitLn64Expr : Expr :=
  .cast s100 .ascribe Ty.u64 neLitLnExpr
private def neLitIExpr : Expr := .local s100 5 Ty.u32
private def neLitI64Expr : Expr :=
  .cast s100 .ascribe Ty.u64 neLitIExpr

private def neLitMul8 (e : Expr) : Expr :=
  .binop s100 Ty.u32 .mul (.intLit s100 Ty.u32 8) e
private def neLitToU6 (e : Expr) : Expr :=
  .cast s100 .ascribe neLitU6 (.cast s100 .intCast neLitU6 e)

private def neLitWExpr : Expr :=
  .deref s100 Ty.u64
    (.cast s100 .ascribe (.ptr true Ty.u64)
      (.cast s100 .ptrCast (.ptr true Ty.u64) neLitQExpr))
private def neLitMaskExpr : Expr :=
  .binop s100 Ty.u64 .sub
    (.binop s100 Ty.u64 .shl
      (.cast s100 .ascribe Ty.u64 (.intLit s100 Ty.u64 1))
      (neLitToU6 (neLitMul8 neLitLnExpr)))
    (.intLit s100 Ty.u64 1)
private def neLitWLocal : Expr := .local s100 5 Ty.u64
private def neLitMaskLocal : Expr := .local s100 6 Ty.u64
private def neLitSkip : Stmt := .skip s100
private def neLitRetTrue : Stmt := .ret s100 (.boolLit s100 true)
private def neLitRetFalse : Stmt := .ret s100 (.boolLit s100 false)
private def neLitInnerCond : Expr :=
  .binop s100 .bool .eq
    (.binop s100 Ty.u64 .bitAnd neLitWLocal neLitMaskLocal)
    neLitLitExpr
private def neLitInnerIf : Stmt :=
  .seq s100
    (.ite s100 neLitInnerCond neLitRetTrue neLitSkip)
    neLitSkip
private def neLitThenOuter : Stmt :=
  .decl s100 .const 5 Ty.u64 neLitWExpr
    (.decl s100 .const 6 Ty.u64 neLitMaskExpr neLitInnerIf)
private def neLitCondOuter : Expr :=
  .binop s100 .bool .eq neLitNExpr neLitLn64Expr
private def neLitStoreI : Stmt :=
  .store s100 neLitEiExpr (.intLit s100 Ty.usize 0) neLitI64Expr
private def neLitStoreLn : Stmt :=
  .store s100 neLitEiExpr (.intLit s100 Ty.usize 0) neLitLn64Expr
private def neLitThenWrite : Stmt := .seq s100 neLitStoreI neLitRetFalse
private def neLitCond1 : Expr :=
  .binop s100 .bool .ge
    (.cast s100 .ascribe Ty.u64 neLitIExpr) neLitNExpr
private def neLitIf1 : Stmt := .ite s100 neLitCond1 neLitThenWrite neLitSkip
private def neLitTruncExpr : Expr :=
  .cast s100 .truncate Ty.u8
    (.binop s100 Ty.u64 .shr neLitLitExpr
      (neLitToU6 (neLitMul8 neLitIExpr)))
private def neLitRhs2 : Expr :=
  .cast s100 .ascribe Ty.u8 neLitTruncExpr
private def neLitIdxExpr : Expr :=
  .index s100 Ty.u8 neLitQExpr
    (.cast s100 .intCast Ty.usize neLitIExpr)
private def neLitCond2 : Expr :=
  .binop s100 .bool .ne neLitIdxExpr neLitRhs2
private def neLitThen2 : Stmt := .seq s100 neLitStoreI neLitRetFalse
private def neLitIf2 : Stmt :=
  .seq s100 (.ite s100 neLitCond2 neLitThen2 neLitSkip) neLitSkip
private def neLitBodyBranch : Stmt := .seq s100 neLitIf1 neLitIf2
private def neLitCondWhile : Expr :=
  .binop s100 .bool .lt neLitIExpr neLitLnExpr
private def neLitContRhs : Expr :=
  .binop s100 Ty.u32 .add neLitIExpr (.intLit s100 Ty.u32 1)
private def neLitContStmt : Stmt :=
  .seq s100 (.assign s100 5 neLitContRhs) neLitSkip
private def neLitBodyFull : Stmt :=
  .seq s100 neLitBodyBranch neLitContStmt
private def neLitWhileStmt : Stmt :=
  .while s100 neLitCondWhile none neLitBodyFull
private def neLitCond3 : Expr :=
  .binop s100 .bool .ne neLitNExpr neLitLn64Expr
private def neLitThen3 : Stmt := .seq s100 neLitStoreLn neLitRetFalse
private def neLitIf3 : Stmt :=
  .seq s100 (.ite s100 neLitCond3 neLitThen3 neLitSkip) neLitRetTrue
private def neLitDeclIBody : Stmt :=
  .seq s100 neLitWhileStmt neLitIf3
private def neLitDeclI : Stmt :=
  .decl s100 .var 5 Ty.u32 (.intLit s100 Ty.u32 0) neLitDeclIBody
private def neLitOuterIte : Stmt :=
  .ite s100 neLitCondOuter neLitThenOuter neLitSkip
private def neLitOuterIf : Stmt :=
  .seq s100 neLitOuterIte neLitDeclI

private theorem neLitFunc_body_eq : neLitFunc.body = neLitOuterIf := rfl

private theorem runTask_expr_eval' (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (e : Expr) (v : Val)
    (hf : exprDepth e ≤ fuel)
    (he : evalNeExpr p st e = some (v, st)) :
    runTask p o fuel (.expr st e) = .ev (.ok v st) :=
  runTask_expr_eval p o fuel e st v st hf he

private theorem evalBin_add_u (w m n : Nat) (h : m + n < 2 ^ w) :
    evalBin .add (.scalar (.int false w m)) (.scalar (.int false w n)) =
      .ok (.scalar (.int false w (m + n))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem pow2_lt_64 (k : Nat) (hk : k < 64) : 2 ^ k < 2 ^ 64 := by
  have hle : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : 2 ^ 63 < 2 ^ 64 := by decide
  omega

private theorem eval_condOuter (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (n ln : Nat)
    (hfuel : 100 ≤ fuel)
    (hn : Env.lookup st.env 1 = some ⟨1, .scalar (.int false 64 n), .const⟩)
    (hln : Env.lookup st.env 3 = some ⟨3, .scalar (.int false 32 ln), .const⟩)
    (hln8 : ln < 8) :
    runTask p o fuel (.expr st neLitCondOuter) =
      .ev (.ok (.scalar (.bool (decide (n = ln)))) st) := by
  have hln64 : ln < 2 ^ 64 := by omega
  apply runTask_expr_eval'
  · simp [exprDepth, neLitCondOuter, neLitNExpr, neLitLn64Expr, neLitLnExpr]
    omega
  simp [evalNeExpr, neLitCondOuter, neLitNExpr, neLitLn64Expr, neLitLnExpr,
    hn, hln, evalCast_ascribe_u64_u32 ln hln64]

private theorem eval_wExpr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8)
    (hfuel : 100 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hq : Env.lookup st.env 0 = some ⟨0, neLitQVal, .const⟩) :
    runTask p o fuel (.expr st neLitWExpr) =
      .ev (.ok (.scalar (.int false 64 (neLitWord qbytes))) st) := by
  apply runTask_expr_eval'
  · simp [exprDepth, neLitWExpr, neLitQExpr, neLitQTy]
    omega
  simp [evalNeExpr, neLitWExpr, neLitQExpr, neLitQTy, hq, hheap, neLitQVal,
    evalCast_ptrCast_word, evalCast_ascribe_wordPtr, neLitWordPtr_readElem]

private theorem eval_maskExpr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (ln : Nat)
    (hfuel : 100 ≤ fuel)
    (hln : Env.lookup st.env 3 = some ⟨3, .scalar (.int false 32 ln), .const⟩)
    (hln8 : ln < 8) :
    runTask p o fuel (.expr st neLitMaskExpr) =
      .ev (.ok (.scalar (.int false 64 (neLitMask ln))) st) := by
  have h8_32 : 8 * ln < 2 ^ 32 := by omega
  have h8_6 : 8 * ln < 2 ^ 6 := by omega
  have h8_64 : 8 * ln < 64 := by omega
  have hpow : 2 ^ (8 * ln) < 2 ^ 64 := pow2_lt_64 (8 * ln) h8_64
  apply runTask_expr_eval'
  · simp [exprDepth, neLitMaskExpr, neLitMul8, neLitToU6, neLitLnExpr,
      neLitU6]
    omega
  simp [evalNeExpr, neLitMaskExpr, neLitMul8, neLitToU6, neLitLnExpr,
    neLitU6, hln, Val.ofIntAt?, SVal.ofIntAt?,
    evalBin_mul_u 32 8 ln h8_32,
    evalCast_intCast_u6_u32 (8 * ln) h8_6,
    evalCast_ascribe_u6_u6 (8 * ln) h8_6,
    evalCast_ascribe_u64_u64 1 (by decide),
    evalBin_shl_mixed 64 6 1 (8 * ln) h8_64,
    Nat.mod_eq_of_lt hpow,
    evalBin_sub_u 64 (2 ^ (8 * ln)) 1 hpow (by
      have : 1 ≤ 2 ^ (8 * ln) := Nat.one_le_pow _ _ (by decide)
      exact this),
    neLitMask]

private theorem eval_innerCond (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (w mask lit : Nat)
    (hfuel : 100 ≤ fuel)
    (hw : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 64 w), .const⟩)
    (hm : Env.lookup st.env 6 = some ⟨6, .scalar (.int false 64 mask), .const⟩)
    (hlit : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 lit), .const⟩) :
    runTask p o fuel (.expr st
        (.binop s100 .bool .eq
          (.binop s100 Ty.u64 .bitAnd neLitWLocal neLitMaskLocal)
          neLitLitExpr)) =
      .ev (.ok (.scalar (.bool (decide ((w &&& mask) = lit)))) st) := by
  apply runTask_expr_eval'
  · simp [exprDepth, neLitWLocal, neLitMaskLocal, neLitLitExpr]
    omega
  simp [evalNeExpr, neLitWLocal, neLitMaskLocal, neLitLitExpr, hw, hm, hlit]

private theorem eval_cond1 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (i n : Nat)
    (hfuel : 100 ≤ fuel)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hn : Env.lookup st.env 1 = some ⟨1, .scalar (.int false 64 n), .const⟩)
    (hi8 : i < 8) :
    runTask p o fuel (.expr st neLitCond1) =
      .ev (.ok (.scalar (.bool (decide (n ≤ i)))) st) := by
  have hi64 : i < 2 ^ 64 := by omega
  apply runTask_expr_eval'
  · simp [exprDepth, neLitCond1, neLitIExpr, neLitNExpr]
    omega
  simp [evalNeExpr, neLitCond1, neLitIExpr, neLitNExpr, hi, hn,
    evalCast_ascribe_u64_u32 i hi64, evalBin_ge_u]

private theorem evalIndex_neQ (qbytes : Nat → UInt8) (i : Nat)
    (hi : i < 8) :
    evalIndex (neLitStartHeap qbytes)
        (Val.manyPtr neLitQPtr Ty.u8)
        (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 8 (qbytes i).toNat)) := by
  have h := neLitQPtr_readByte qbytes i hi
  simp [evalIndex, Val.asNat?, h, liftAccessExcept]

private theorem eval_cond2 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (i lit : Nat)
    (hfuel : 100 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hq : Env.lookup st.env 0 = some ⟨0, neLitQVal, .const⟩)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hlit : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 lit), .const⟩)
    (hi8 : i < 8) :
    runTask p o fuel (.expr st neLitCond2) =
      .ev (.ok (.scalar (.bool
        (decide ((qbytes i).toNat ≠ (lit / 2 ^ (8 * i)) % 256)))) st) := by
  have hi32 : i < 2 ^ 32 := by omega
  have h8_32 : 8 * i < 2 ^ 32 := by omega
  have h8_6 : 8 * i < 2 ^ 6 := by omega
  have h8_64 : 8 * i < 64 := by omega
  have hmod256 : 2 ^ 8 = 256 := by decide
  apply runTask_expr_eval'
  · simp [exprDepth, neLitCond2, neLitIdxExpr, neLitRhs2, neLitTruncExpr,
      neLitMul8, neLitToU6, neLitQExpr, neLitQTy, neLitLitExpr, neLitIExpr,
      neLitU6]
    omega
  have hbyte := neLitQPtr_readByte qbytes i hi8
  simp [evalNeExpr, neLitCond2, neLitIdxExpr, neLitRhs2, neLitTruncExpr,
    neLitMul8, neLitToU6, neLitQExpr, neLitQTy, neLitLitExpr, neLitIExpr,
    neLitU6, hq, hi, hlit, hheap, neLitQVal, Val.ofIntAt?, SVal.ofIntAt?,
    evalCast_intCast_usize_u32 i hi32,
    evalBin_mul_u 32 8 i h8_32,
    evalCast_intCast_u6_u32 (8 * i) h8_6,
    evalCast_ascribe_u6_u6 (8 * i) h8_6,
    evalBin_shr_mixed 64 6 lit (8 * i) h8_64,
    evalCast_truncate_u8_u64 (lit / 2 ^ (8 * i)),
    evalCast_ascribe_u8_u8 ((lit / 2 ^ (8 * i)) % 2 ^ 8) (by
      exact Nat.mod_lt _ (by decide)),
    hbyte, evalIndex_neQ qbytes i hi8, hmod256]

private theorem eval_cond3 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (n ln : Nat)
    (hfuel : 100 ≤ fuel)
    (hn : Env.lookup st.env 1 = some ⟨1, .scalar (.int false 64 n), .const⟩)
    (hln : Env.lookup st.env 3 = some ⟨3, .scalar (.int false 32 ln), .const⟩)
    (hln8 : ln < 8) :
    runTask p o fuel (.expr st neLitCond3) =
      .ev (.ok (.scalar (.bool (decide (n ≠ ln)))) st) := by
  have hln64 : ln < 2 ^ 64 := by omega
  apply runTask_expr_eval'
  · simp [exprDepth, neLitCond3, neLitNExpr, neLitLn64Expr, neLitLnExpr]
    omega
  simp [evalNeExpr, neLitCond3, neLitNExpr, neLitLn64Expr, neLitLnExpr,
    hn, hln, evalCast_ascribe_u64_u32 ln hln64]

private theorem eval_condWhile (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (i ln : Nat)
    (hfuel : 100 ≤ fuel)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hln : Env.lookup st.env 3 = some ⟨3, .scalar (.int false 32 ln), .const⟩) :
    runTask p o fuel (.expr st neLitCondWhile) =
      .ev (.ok (.scalar (.bool (decide (i < ln)))) st) := by
  apply runTask_expr_eval'
  · simp [exprDepth, neLitCondWhile, neLitIExpr, neLitLnExpr]
    omega
  simp [evalNeExpr, neLitCondWhile, neLitIExpr, neLitLnExpr, hi, hln]

private theorem eval_contRhs (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (i : Nat)
    (hfuel : 100 ≤ fuel)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hi8 : i < 8) :
    runTask p o fuel (.expr st neLitContRhs) =
      .ev (.ok (.scalar (.int false 32 (i + 1))) st) := by
  have hadd : i + 1 < 2 ^ 32 := by omega
  apply runTask_expr_eval'
  · simp [exprDepth, neLitContRhs, neLitIExpr]
    omega
  simp [evalNeExpr, neLitContRhs, neLitIExpr, hi, Val.ofIntAt?, SVal.ofIntAt?,
    evalBin_add_u 32 i 1 hadd]

private theorem eval_i64Expr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (i : Nat)
    (hfuel : 100 ≤ fuel)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hi8 : i < 8) :
    runTask p o fuel (.expr st neLitI64Expr) =
      .ev (.ok (.scalar (.int false 64 i)) st) := by
  have hi64 : i < 2 ^ 64 := by omega
  apply runTask_expr_eval'
  · simp [exprDepth, neLitI64Expr, neLitIExpr]
    omega
  simp [evalNeExpr, neLitI64Expr, neLitIExpr, hi,
    evalCast_ascribe_u64_u32 i hi64]

private theorem eval_ln64Expr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (ln : Nat)
    (hfuel : 100 ≤ fuel)
    (hln : Env.lookup st.env 3 = some ⟨3, .scalar (.int false 32 ln), .const⟩)
    (hln8 : ln < 8) :
    runTask p o fuel (.expr st neLitLn64Expr) =
      .ev (.ok (.scalar (.int false 64 ln)) st) := by
  have hln64 : ln < 2 ^ 64 := by omega
  apply runTask_expr_eval'
  · simp [exprDepth, neLitLn64Expr, neLitLnExpr]
    omega
  simp [evalNeExpr, neLitLn64Expr, neLitLnExpr, hln,
    evalCast_ascribe_u64_u32 ln hln64]

/-! ## Loop environment and statement helpers -/

private def neLitParams (q n lit ln ei : Val) : Env :=
  [⟨0, q, .const⟩, ⟨1, n, .const⟩, ⟨2, lit, .const⟩,
   ⟨3, ln, .const⟩, ⟨4, ei, .const⟩]

private def neLitEnv (q n lit ln ei : Val) (i : Nat) (extra : Env) : Env :=
  ⟨5, .scalar (.int false 32 i), .var⟩ :: extra ++ neLitParams q n lit ln ei

private def neLitLoopState (qbytes : Nat → UInt8) (n lit ln : Nat)
    (extra : Env) (i : Nat) : State :=
  { initialState with
    heap := neLitStartHeap qbytes
    env := neLitEnv neLitQVal (.scalar (.int false 64 n))
      (.scalar (.int false 64 lit)) (.scalar (.int false 32 ln))
      neLitEiVal i extra }

private theorem lookup_append (a b : Env) (x : LocalId) :
    Env.lookup (a ++ b) x =
      match Env.lookup a x with
      | some v => some v
      | none => Env.lookup b x := by
  induction a with
  | nil => simp [Env.lookup]
  | cons h t ih =>
      simp only [List.cons_append, Env.lookup]
      by_cases hx : h.id = x
      · simp [hx]
      · simp [hx, ih]

private def neLitParamsVals (n lit ln : Nat) : Env :=
  neLitParams neLitQVal (.scalar (.int false 64 n))
    (.scalar (.int false 64 lit)) (.scalar (.int false 32 ln)) neLitEiVal

private def neLitFastExtra (qbytes : Nat → UInt8) (n lit ln : Nat) : Env :=
  [⟨6, .scalar (.int false 64 (neLitMask ln)), .const⟩,
   ⟨5, .scalar (.int false 64 (neLitWord qbytes)), .const⟩]

private def neLitFastEnv (qbytes : Nat → UInt8) (n lit ln : Nat) : Env :=
  neLitFastExtra qbytes n lit ln ++ neLitParamsVals n lit ln

private def neLitEntryState (qbytes : Nat → UInt8) (n lit ln : Nat) : State :=
  { initialState with
    heap := neLitStartHeap qbytes
    env := neLitParamsVals n lit ln }

private theorem neLitParamsVals_lookup0 (n lit ln : Nat) :
    Env.lookup (neLitParamsVals n lit ln) 0 = some ⟨0, neLitQVal, .const⟩ := by
  simp [neLitParamsVals, neLitParams, Env.lookup]

private theorem neLitParamsVals_lookup1 (n lit ln : Nat) :
    Env.lookup (neLitParamsVals n lit ln) 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩ := by
  simp [neLitParamsVals, neLitParams, Env.lookup]

private theorem neLitParamsVals_lookup2 (n lit ln : Nat) :
    Env.lookup (neLitParamsVals n lit ln) 2 =
      some ⟨2, .scalar (.int false 64 lit), .const⟩ := by
  simp [neLitParamsVals, neLitParams, Env.lookup]

private theorem neLitParamsVals_lookup3 (n lit ln : Nat) :
    Env.lookup (neLitParamsVals n lit ln) 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩ := by
  simp [neLitParamsVals, neLitParams, Env.lookup]

private theorem neLitParamsVals_lookup4 (n lit ln : Nat) :
    Env.lookup (neLitParamsVals n lit ln) 4 = some ⟨4, neLitEiVal, .const⟩ := by
  simp [neLitParamsVals, neLitParams, Env.lookup]

private theorem neLitFastEnv_lookup5 (qbytes : Nat → UInt8) (n lit ln : Nat) :
    Env.lookup (neLitFastEnv qbytes n lit ln) 5 =
      some ⟨5, .scalar (.int false 64 (neLitWord qbytes)), .const⟩ := by
  simp [neLitFastEnv, neLitFastExtra, lookup_append, Env.lookup]

private theorem neLitFastEnv_lookup6 (qbytes : Nat → UInt8) (n lit ln : Nat) :
    Env.lookup (neLitFastEnv qbytes n lit ln) 6 =
      some ⟨6, .scalar (.int false 64 (neLitMask ln)), .const⟩ := by
  simp [neLitFastEnv, neLitFastExtra, Env.lookup]

private theorem neLitFastEnv_lookup2 (qbytes : Nat → UInt8) (n lit ln : Nat) :
    Env.lookup (neLitFastEnv qbytes n lit ln) 2 =
      some ⟨2, .scalar (.int false 64 lit), .const⟩ := by
  simp [neLitFastEnv, neLitFastExtra, lookup_append, Env.lookup,
    neLitParamsVals, neLitParams]

private theorem neLitFastEnv_lookup3 (qbytes : Nat → UInt8) (n lit ln : Nat) :
    Env.lookup (neLitFastEnv qbytes n lit ln) 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩ := by
  simp [neLitFastEnv, neLitFastExtra, lookup_append, Env.lookup,
    neLitParamsVals, neLitParams]

private theorem neLitFastEnv_lookup1 (qbytes : Nat → UInt8) (n lit ln : Nat) :
    Env.lookup (neLitFastEnv qbytes n lit ln) 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩ := by
  simp [neLitFastEnv, neLitFastExtra, lookup_append, Env.lookup,
    neLitParamsVals, neLitParams]

private theorem neLitFastEnv_lookup0 (qbytes : Nat → UInt8) (n lit ln : Nat) :
    Env.lookup (neLitFastEnv qbytes n lit ln) 0 =
      some ⟨0, neLitQVal, .const⟩ := by
  simp [neLitFastEnv, neLitFastExtra, lookup_append, Env.lookup,
    neLitParamsVals, neLitParams]

private theorem neLitFastEnv_lookup4 (qbytes : Nat → UInt8) (n lit ln : Nat) :
    Env.lookup (neLitFastEnv qbytes n lit ln) 4 =
      some ⟨4, neLitEiVal, .const⟩ := by
  simp [neLitFastEnv, neLitFastExtra, lookup_append, Env.lookup,
    neLitParamsVals, neLitParams]

private theorem neLitEnv_lookup5 (q n lit ln ei : Val) (i : Nat) (extra : Env) :
    Env.lookup (neLitEnv q n lit ln ei i extra) 5 =
      some ⟨5, .scalar (.int false 32 i), .var⟩ := by
  simp [neLitEnv, Env.lookup]

private theorem neLitEnv_lookup0 (q n lit ln ei : Val) (i : Nat) (extra : Env)
    (he : Env.lookup extra 0 = none) :
    Env.lookup (neLitEnv q n lit ln ei i extra) 0 = some ⟨0, q, .const⟩ := by
  simp [neLitEnv, Env.lookup, lookup_append, he, neLitParams]

private theorem neLitEnv_lookup1 (q n lit ln ei : Val) (i : Nat) (extra : Env)
    (he : Env.lookup extra 1 = none) :
    Env.lookup (neLitEnv q n lit ln ei i extra) 1 = some ⟨1, n, .const⟩ := by
  simp [neLitEnv, Env.lookup, lookup_append, he, neLitParams]

private theorem neLitEnv_lookup2 (q n lit ln ei : Val) (i : Nat) (extra : Env)
    (he : Env.lookup extra 2 = none) :
    Env.lookup (neLitEnv q n lit ln ei i extra) 2 = some ⟨2, lit, .const⟩ := by
  simp [neLitEnv, Env.lookup, lookup_append, he, neLitParams]

private theorem neLitEnv_lookup3 (q n lit ln ei : Val) (i : Nat) (extra : Env)
    (he : Env.lookup extra 3 = none) :
    Env.lookup (neLitEnv q n lit ln ei i extra) 3 = some ⟨3, ln, .const⟩ := by
  simp [neLitEnv, Env.lookup, lookup_append, he, neLitParams]

private theorem neLitEnv_lookup4 (q n lit ln ei : Val) (i : Nat) (extra : Env)
    (he : Env.lookup extra 4 = none) :
    Env.lookup (neLitEnv q n lit ln ei i extra) 4 = some ⟨4, ei, .const⟩ := by
  simp [neLitEnv, Env.lookup, lookup_append, he, neLitParams]

private theorem neLitEnv_assign (q n lit ln ei : Val) (i : Nat) (extra : Env) :
    Env.assign? (neLitEnv q n lit ln ei i extra) 5
        (.scalar (.int false 32 (i + 1))) =
      .ok (neLitEnv q n lit ln ei (i + 1) extra) := by
  simp [neLitEnv, Env.assign?]

private theorem runTask_expr_boolLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (b : Bool) (hfuel : 100 ≤ fuel) :
    runTask p o fuel (.expr st (.boolLit s100 b)) =
      .ev (.ok (.scalar (.bool b)) st) := by
  apply runTask_expr_eval'
  · simp [exprDepth]
    omega
  rfl

private theorem runTask_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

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

private theorem runTask_stmt_assign (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (x : LocalId) (rhs : Expr)
    (v : Val) (st1 : State) (env' : Env)
    (hrhs : runTask p o fuel (.expr st rhs) = .ev (.ok v st1))
    (hassign : Env.assign? st1.env x v = .ok env') :
    runTask p o (fuel + 1) (.stmt st (.assign s x rhs)) =
      .ex (.normal { st1 with env := env' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hassign]

private theorem runTask_stmt_store_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (base idx rhs : Expr)
    (d : PtrDesc) (elem : Ty) (st1 : State) (vi : Val) (st2 : State)
    (v : Val) (st3 : State) (h' : Heap)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elem) st1))
    (hidx : runTask p o fuel (.expr st1 idx) = .ev (.ok vi st2))
    (hvi : vi.asNat? = some 0)
    (hrhs : runTask p o fuel (.expr st2 rhs) = .ev (.ok v st3))
    (hwrite : PtrOps.writeVal? d elem st3.heap 0 v = .ok h') :
    runTask p o (fuel + 1) (.stmt st (.store s base idx rhs)) =
      .ex (.normal { st3 with heap := h' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hidx, hvi, hrhs, hwrite]

private theorem runTask_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (v : Val) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem neLitLoopState_lookups (qbytes : Nat → UInt8) (n lit ln : Nat)
    (extra : Env) (i : Nat)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none) :
    Env.lookup (neLitLoopState qbytes n lit ln extra i).env 0 =
        some ⟨0, neLitQVal, .const⟩ ∧
    Env.lookup (neLitLoopState qbytes n lit ln extra i).env 1 =
        some ⟨1, .scalar (.int false 64 n), .const⟩ ∧
    Env.lookup (neLitLoopState qbytes n lit ln extra i).env 2 =
        some ⟨2, .scalar (.int false 64 lit), .const⟩ ∧
    Env.lookup (neLitLoopState qbytes n lit ln extra i).env 3 =
        some ⟨3, .scalar (.int false 32 ln), .const⟩ ∧
    Env.lookup (neLitLoopState qbytes n lit ln extra i).env 4 =
        some ⟨4, neLitEiVal, .const⟩ ∧
    Env.lookup (neLitLoopState qbytes n lit ln extra i).env 5 =
        some ⟨5, .scalar (.int false 32 i), .var⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [neLitLoopState] using
      neLitEnv_lookup0 neLitQVal (.scalar (.int false 64 n))
        (.scalar (.int false 64 lit)) (.scalar (.int false 32 ln))
        neLitEiVal i extra hE0
  · simpa [neLitLoopState] using
      neLitEnv_lookup1 neLitQVal (.scalar (.int false 64 n))
        (.scalar (.int false 64 lit)) (.scalar (.int false 32 ln))
        neLitEiVal i extra hE1
  · simpa [neLitLoopState] using
      neLitEnv_lookup2 neLitQVal (.scalar (.int false 64 n))
        (.scalar (.int false 64 lit)) (.scalar (.int false 32 ln))
        neLitEiVal i extra hE2
  · simpa [neLitLoopState] using
      neLitEnv_lookup3 neLitQVal (.scalar (.int false 64 n))
        (.scalar (.int false 64 lit)) (.scalar (.int false 32 ln))
        neLitEiVal i extra hE3
  · simpa [neLitLoopState] using
      neLitEnv_lookup4 neLitQVal (.scalar (.int false 64 n))
        (.scalar (.int false 64 lit)) (.scalar (.int false 32 ln))
        neLitEiVal i extra hE4
  · simpa [neLitLoopState] using
      neLitEnv_lookup5 neLitQVal (.scalar (.int false 64 n))
        (.scalar (.int false 64 lit)) (.scalar (.int false 32 ln))
        neLitEiVal i extra

private theorem runTask_stmt_ite_true (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span)
    (condE : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbranch : runTask p o fuel (.stmt st tB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runTask_stmt_ite_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (condE : Expr) (tB eB : Stmt)
    (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool false)) st))
    (hbranch : runTask p o fuel (.stmt st eB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runSkip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 1 ≤ fuel) :
    runTask p o fuel (.stmt st neLitSkip) = .ex (.normal st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  exact runTask_stmt_skip p o F st s100

private theorem runRetFalse (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 101 ≤ fuel) :
    runTask p o fuel (.stmt st neLitRetFalse) =
      .ex (.returned (.scalar (.bool false)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 100 ≤ F := by omega
  have hexpr := runTask_expr_boolLit p o F st false hF
  have hret := runTask_stmt_ret p o F st s100 (.boolLit s100 false)
    (.scalar (.bool false)) st hexpr
  simpa [neLitRetFalse] using hret

private theorem runRetTrue (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 101 ≤ fuel) :
    runTask p o fuel (.stmt st neLitRetTrue) =
      .ex (.returned (.scalar (.bool true)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 100 ≤ F := by omega
  have hexpr := runTask_expr_boolLit p o F st true hF
  have hret := runTask_stmt_ret p o F st s100 (.boolLit s100 true)
    (.scalar (.bool true)) st hexpr
  simpa [neLitRetTrue] using hret

private theorem runStoreI (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (i : Nat)
    (hfuel : 101 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hei : Env.lookup st.env 4 = some ⟨4, neLitEiVal, .const⟩)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hi8 : i < 8) :
    runTask p o fuel (.stmt st neLitStoreI) =
      .ex (.normal { st with heap := neLitHeapWith qbytes i }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 100 ≤ F := by omega
  have hbaseE : evalNeExpr p st neLitEiExpr = some (neLitEiVal, st) := by
    simp [evalNeExpr, neLitEiExpr, hei, neLitEiTy, neLitEiVal]
  have hbase : runTask p o F (.expr st neLitEiExpr) =
      .ev (.ok neLitEiVal st) := by
    apply runTask_expr_eval'
    · simp [exprDepth, neLitEiExpr]
      omega
    · exact hbaseE
  have hzero64 : (0 : Nat) < 2 ^ 64 := by decide
  have hidxE : evalNeExpr p st (.intLit s100 Ty.usize 0) =
      some (.scalar (.int false 64 0), st) := by
    simp [evalNeExpr, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hzero64]
  have hidx : runTask p o F (.expr st (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st) := by
    apply runTask_expr_eval'
    · simp [exprDepth]
      omega
    · exact hidxE
  have hrhs := eval_i64Expr p o F st i hF hi hi8
  have hwrite0 := neLitEi_write qbytes i (by omega)
  have hwrite : PtrOps.writeVal? neLitEiPtr Ty.u64 st.heap 0
      (.scalar (.int false 64 i)) =
      .ok (neLitHeapWith qbytes i) := by
    rw [hheap]
    exact hwrite0
  have hvi : (Val.scalar (.int false 64 0)).asNat? = some 0 := by
    simp [Val.asNat?]
  have hstore := runTask_stmt_store_ptr p o F st s100 neLitEiExpr
    (.intLit s100 Ty.usize 0) neLitI64Expr neLitEiPtr Ty.u64 st
    (.scalar (.int false 64 0)) st (.scalar (.int false 64 i)) st
    (neLitHeapWith qbytes i) hbase hidx hvi hrhs hwrite
  simpa [neLitStoreI] using hstore

private theorem runStoreLn (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (ln : Nat)
    (hfuel : 101 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hei : Env.lookup st.env 4 = some ⟨4, neLitEiVal, .const⟩)
    (hln : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩)
    (hln8 : ln < 8) :
    runTask p o fuel (.stmt st neLitStoreLn) =
      .ex (.normal { st with heap := neLitHeapWith qbytes ln }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 100 ≤ F := by omega
  have hbaseE : evalNeExpr p st neLitEiExpr = some (neLitEiVal, st) := by
    simp [evalNeExpr, neLitEiExpr, hei, neLitEiTy, neLitEiVal]
  have hbase : runTask p o F (.expr st neLitEiExpr) =
      .ev (.ok neLitEiVal st) := by
    apply runTask_expr_eval'
    · simp [exprDepth, neLitEiExpr]
      omega
    · exact hbaseE
  have hzero64 : (0 : Nat) < 2 ^ 64 := by decide
  have hidxE : evalNeExpr p st (.intLit s100 Ty.usize 0) =
      some (.scalar (.int false 64 0), st) := by
    simp [evalNeExpr, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hzero64]
  have hidx : runTask p o F (.expr st (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st) := by
    apply runTask_expr_eval'
    · simp [exprDepth]
      omega
    · exact hidxE
  have hrhs := eval_ln64Expr p o F st ln hF hln hln8
  have hwrite0 := neLitEi_write qbytes ln (by omega)
  have hwrite : PtrOps.writeVal? neLitEiPtr Ty.u64 st.heap 0
      (.scalar (.int false 64 ln)) =
      .ok (neLitHeapWith qbytes ln) := by
    rw [hheap]
    exact hwrite0
  have hvi : (Val.scalar (.int false 64 0)).asNat? = some 0 := by
    simp [Val.asNat?]
  have hstore := runTask_stmt_store_ptr p o F st s100 neLitEiExpr
    (.intLit s100 Ty.usize 0) neLitLn64Expr neLitEiPtr Ty.u64 st
    (.scalar (.int false 64 0)) st (.scalar (.int false 64 ln)) st
    (neLitHeapWith qbytes ln) hbase hidx hvi hrhs hwrite
  simpa [neLitStoreLn] using hstore

private theorem runThenWrite (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (i : Nat)
    (hfuel : 102 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hei : Env.lookup st.env 4 = some ⟨4, neLitEiVal, .const⟩)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hi8 : i < 8) :
    runTask p o fuel (.stmt st neLitThenWrite) =
      .ex (.returned (.scalar (.bool false))
        { st with heap := neLitHeapWith qbytes i }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 101 ≤ F := by omega
  have hstore := runStoreI p o F st qbytes i hF hheap hei hi hi8
  let st' : State := { st with heap := neLitHeapWith qbytes i }
  have hret := runRetFalse p o F st' (by omega)
  have hseq := runTask_stmt_seq p o F st s100 neLitStoreI neLitRetFalse
    st' (.ex (.returned (.scalar (.bool false)) st')) hstore hret
  simpa [neLitThenWrite, st'] using hseq

private theorem runThen3 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (ln : Nat)
    (hfuel : 102 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hei : Env.lookup st.env 4 = some ⟨4, neLitEiVal, .const⟩)
    (hln : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩)
    (hln8 : ln < 8) :
    runTask p o fuel (.stmt st neLitThen3) =
      .ex (.returned (.scalar (.bool false))
        { st with heap := neLitHeapWith qbytes ln }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 101 ≤ F := by omega
  have hstore := runStoreLn p o F st qbytes ln hF hheap hei hln hln8
  let st' : State := { st with heap := neLitHeapWith qbytes ln }
  have hret := runRetFalse p o F st' (by omega)
  have hseq := runTask_stmt_seq p o F st s100 neLitStoreLn neLitRetFalse
    st' (.ex (.returned (.scalar (.bool false)) st')) hstore hret
  simpa [neLitThen3, st'] using hseq

private theorem runIf1True (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (n i : Nat)
    (hfuel : 103 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hn : Env.lookup st.env 1 = some ⟨1, .scalar (.int false 64 n), .const⟩)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hei : Env.lookup st.env 4 = some ⟨4, neLitEiVal, .const⟩)
    (hi8 : i < 8) (hge : n ≤ i) :
    runTask p o fuel (.stmt st neLitIf1) =
      .ex (.returned (.scalar (.bool false))
        { st with heap := neLitHeapWith qbytes i }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF100 : 100 ≤ F := by omega
  have hF102 : 102 ≤ F := by omega
  have hc := eval_cond1 p o F st i n hF100 hi hn hi8
  have hct : runTask p o F (.expr st neLitCond1) =
      .ev (.ok (.scalar (.bool true)) st) := by
    simpa [decide_eq_true hge] using hc
  have hbr := runThenWrite p o F st qbytes i hF102 hheap hei hi hi8
  have hite := runTask_stmt_ite_true p o F st s100 neLitCond1
    neLitThenWrite neLitSkip _ hct hbr
  simpa [neLitIf1, neLitThenWrite] using hite

private theorem runIf1False (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (n i : Nat)
    (hfuel : 103 ≤ fuel)
    (hn : Env.lookup st.env 1 = some ⟨1, .scalar (.int false 64 n), .const⟩)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hi8 : i < 8) (hlt : ¬ n ≤ i) :
    runTask p o fuel (.stmt st neLitIf1) = .ex (.normal st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF100 : 100 ≤ F := by omega
  have hF1 : 1 ≤ F := by omega
  have hc := eval_cond1 p o F st i n hF100 hi hn hi8
  have hcf : runTask p o F (.expr st neLitCond1) =
      .ev (.ok (.scalar (.bool false)) st) := by
    simpa [decide_eq_false hlt] using hc
  have hbr := runSkip p o F st hF1
  have hite := runTask_stmt_ite_false p o F st s100 neLitCond1
    neLitThenWrite neLitSkip _ hcf hbr
  simpa [neLitIf1, neLitThenWrite] using hite

private theorem runIte2True (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (i lit : Nat)
    (hfuel : 103 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hq : Env.lookup st.env 0 = some ⟨0, neLitQVal, .const⟩)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hlit : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 lit), .const⟩)
    (hei : Env.lookup st.env 4 = some ⟨4, neLitEiVal, .const⟩)
    (hi8 : i < 8)
    (hbad : (qbytes i).toNat ≠ (lit / 2 ^ (8 * i)) % 256) :
    runTask p o fuel (.stmt st (.ite s100 neLitCond2 neLitThen2 neLitSkip)) =
      .ex (.returned (.scalar (.bool false))
        { st with heap := neLitHeapWith qbytes i }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF100 : 100 ≤ F := by omega
  have hF102 : 102 ≤ F := by omega
  have hc := eval_cond2 p o F st qbytes i lit hF100 hheap hq hi hlit hi8
  have hct : runTask p o F (.expr st neLitCond2) =
      .ev (.ok (.scalar (.bool true)) st) := by
    simpa [decide_eq_true hbad] using hc
  have hbr0 := runThenWrite p o F st qbytes i hF102 hheap hei hi hi8
  have hbr : runTask p o F (.stmt st neLitThen2) =
      .ex (.returned (.scalar (.bool false))
        { st with heap := neLitHeapWith qbytes i }) := by
    simpa [neLitThen2, neLitThenWrite] using hbr0
  have hite := runTask_stmt_ite_true p o F st s100 neLitCond2
    neLitThen2 neLitSkip _ hct hbr
  exact hite

private theorem runIte2False (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (i lit : Nat)
    (hfuel : 103 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hq : Env.lookup st.env 0 = some ⟨0, neLitQVal, .const⟩)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hlit : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 lit), .const⟩)
    (hi8 : i < 8)
    (hgood : (qbytes i).toNat = (lit / 2 ^ (8 * i)) % 256) :
    runTask p o fuel (.stmt st (.ite s100 neLitCond2 neLitThen2 neLitSkip)) =
      .ex (.normal st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF100 : 100 ≤ F := by omega
  have hF1 : 1 ≤ F := by omega
  have hne : ¬ ((qbytes i).toNat ≠ (lit / 2 ^ (8 * i)) % 256) := by omega
  have hc := eval_cond2 p o F st qbytes i lit hF100 hheap hq hi hlit hi8
  have hcf : runTask p o F (.expr st neLitCond2) =
      .ev (.ok (.scalar (.bool false)) st) := by
    simpa [decide_eq_false hne] using hc
  have hbr := runSkip p o F st hF1
  have hite := runTask_stmt_ite_false p o F st s100 neLitCond2
    neLitThen2 neLitSkip _ hcf hbr
  exact hite

private theorem runIf2True (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (i lit : Nat)
    (hfuel : 104 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hq : Env.lookup st.env 0 = some ⟨0, neLitQVal, .const⟩)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hlit : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 lit), .const⟩)
    (hei : Env.lookup st.env 4 = some ⟨4, neLitEiVal, .const⟩)
    (hi8 : i < 8)
    (hbad : (qbytes i).toNat ≠ (lit / 2 ^ (8 * i)) % 256) :
    runTask p o fuel (.stmt st neLitIf2) =
      .ex (.returned (.scalar (.bool false))
        { st with heap := neLitHeapWith qbytes i }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF103 : 103 ≤ F := by omega
  have hite := runIte2True p o F st qbytes i lit hF103 hheap hq hi hlit
    hei hi8 hbad
  have hseq := runTask_stmt_seq_returned p o F st s100
    (.ite s100 neLitCond2 neLitThen2 neLitSkip) neLitSkip
    (.scalar (.bool false)) { st with heap := neLitHeapWith qbytes i } hite
  simpa [neLitIf2] using hseq

private theorem runIf2False (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (i lit : Nat)
    (hfuel : 104 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hq : Env.lookup st.env 0 = some ⟨0, neLitQVal, .const⟩)
    (hi : Env.lookup st.env 5 = some ⟨5, .scalar (.int false 32 i), .var⟩)
    (hlit : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 lit), .const⟩)
    (hi8 : i < 8)
    (hgood : (qbytes i).toNat = (lit / 2 ^ (8 * i)) % 256) :
    runTask p o fuel (.stmt st neLitIf2) = .ex (.normal st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF103 : 103 ≤ F := by omega
  have hF1 : 1 ≤ F := by omega
  have hite := runIte2False p o F st qbytes i lit hF103 hheap hq hi hlit
    hi8 hgood
  have hsk := runSkip p o F st hF1
  have hseq := runTask_stmt_seq p o F st s100
    (.ite s100 neLitCond2 neLitThen2 neLitSkip) neLitSkip st
    (.ex (.normal st)) hite hsk
  simpa [neLitIf2] using hseq

private theorem runContStmt (p : Program) (o : ExternOracle)
    (fuel : Nat) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (extra : Env) (i : Nat)
    (hfuel : 102 ≤ fuel)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none)
    (hi8 : i < 8) :
    runTask p o fuel
        (.stmt (neLitLoopState qbytes n lit ln extra i) neLitContStmt) =
      .ex (.normal (neLitLoopState qbytes n lit ln extra (i + 1))) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  have hG100 : 100 ≤ G := by omega
  have hG1 : 1 ≤ G := by omega
  have hlook := neLitLoopState_lookups qbytes n lit ln extra i
    hE0 hE1 hE2 hE3 hE4
  obtain ⟨_, _, _, _, _, hi⟩ := hlook
  have hrhs := eval_contRhs p o G (neLitLoopState qbytes n lit ln extra i)
    i hG100 hi hi8
  have hassign :
      Env.assign? (neLitLoopState qbytes n lit ln extra i).env 5
          (.scalar (.int false 32 (i + 1))) =
        .ok (neLitLoopState qbytes n lit ln extra (i + 1)).env := by
    simpa [neLitLoopState] using
      neLitEnv_assign neLitQVal (.scalar (.int false 64 n))
        (.scalar (.int false 64 lit)) (.scalar (.int false 32 ln))
        neLitEiVal i extra
  have hass := runTask_stmt_assign p o G
    (neLitLoopState qbytes n lit ln extra i) s100 5 neLitContRhs
    (.scalar (.int false 32 (i + 1)))
    (neLitLoopState qbytes n lit ln extra i)
    (neLitLoopState qbytes n lit ln extra (i + 1)).env hrhs hassign
  let stNext : State :=
    { neLitLoopState qbytes n lit ln extra i with
      env := (neLitLoopState qbytes n lit ln extra (i + 1)).env }
  have hsk := runSkip p o (G + 1) stNext (by omega)
  have hseq := runTask_stmt_seq p o (G + 1)
    (neLitLoopState qbytes n lit ln extra i) s100
    (.assign s100 5 neLitContRhs) neLitSkip stNext
    (.ex (.normal stNext)) hass hsk
  simpa [neLitContStmt, stNext, neLitLoopState] using hseq

private theorem runBodyBranchReturnN (p : Program) (o : ExternOracle)
    (fuel : Nat) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (extra : Env) (i : Nat)
    (hfuel : 105 ≤ fuel)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none)
    (hi8 : i < 8) (hge : n ≤ i) :
    runTask p o fuel
        (.stmt (neLitLoopState qbytes n lit ln extra i) neLitBodyBranch) =
      .ex (.returned (.scalar (.bool false))
        { neLitLoopState qbytes n lit ln extra i with
          heap := neLitHeapWith qbytes i }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF103 : 103 ≤ F := by omega
  have hlook := neLitLoopState_lookups qbytes n lit ln extra i
    hE0 hE1 hE2 hE3 hE4
  obtain ⟨hq, hn, hlit, hln, hei, hi⟩ := hlook
  have hheap : (neLitLoopState qbytes n lit ln extra i).heap =
      neLitStartHeap qbytes := rfl
  have hif := runIf1True p o F (neLitLoopState qbytes n lit ln extra i)
    qbytes n i hF103 hheap hn hi hei hi8 hge
  have hseq := runTask_stmt_seq_returned p o F
    (neLitLoopState qbytes n lit ln extra i) s100 neLitIf1 neLitIf2
    (.scalar (.bool false))
    { neLitLoopState qbytes n lit ln extra i with
      heap := neLitHeapWith qbytes i } hif
  simpa [neLitBodyBranch] using hseq

private theorem runBodyBranchReturnByte (p : Program) (o : ExternOracle)
    (fuel : Nat) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (extra : Env) (i : Nat)
    (hfuel : 105 ≤ fuel)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none)
    (hi8 : i < 8) (hlt : ¬ n ≤ i)
    (hbad : (qbytes i).toNat ≠ (lit / 2 ^ (8 * i)) % 256) :
    runTask p o fuel
        (.stmt (neLitLoopState qbytes n lit ln extra i) neLitBodyBranch) =
      .ex (.returned (.scalar (.bool false))
        { neLitLoopState qbytes n lit ln extra i with
          heap := neLitHeapWith qbytes i }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF103 : 103 ≤ F := by omega
  have hF104 : 104 ≤ F := by omega
  have hlook := neLitLoopState_lookups qbytes n lit ln extra i
    hE0 hE1 hE2 hE3 hE4
  obtain ⟨hq, hn, hlit, hln, hei, hi⟩ := hlook
  have hheap : (neLitLoopState qbytes n lit ln extra i).heap =
      neLitStartHeap qbytes := rfl
  have hif1 := runIf1False p o F (neLitLoopState qbytes n lit ln extra i)
    n i hF103 hn hi hi8 hlt
  have hif2 := runIf2True p o F (neLitLoopState qbytes n lit ln extra i)
    qbytes i lit hF104 hheap hq hi hlit hei hi8 hbad
  have hseq := runTask_stmt_seq p o F
    (neLitLoopState qbytes n lit ln extra i) s100 neLitIf1 neLitIf2
    (neLitLoopState qbytes n lit ln extra i)
    (.ex (.returned (.scalar (.bool false))
      { neLitLoopState qbytes n lit ln extra i with
        heap := neLitHeapWith qbytes i })) hif1 hif2
  simpa [neLitBodyBranch] using hseq

private theorem runBodyBranchNormal (p : Program) (o : ExternOracle)
    (fuel : Nat) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (extra : Env) (i : Nat)
    (hfuel : 105 ≤ fuel)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none)
    (hi8 : i < 8) (hlt : ¬ n ≤ i)
    (hgood : (qbytes i).toNat = (lit / 2 ^ (8 * i)) % 256) :
    runTask p o fuel
        (.stmt (neLitLoopState qbytes n lit ln extra i) neLitBodyBranch) =
      .ex (.normal (neLitLoopState qbytes n lit ln extra i)) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF103 : 103 ≤ F := by omega
  have hF104 : 104 ≤ F := by omega
  have hlook := neLitLoopState_lookups qbytes n lit ln extra i
    hE0 hE1 hE2 hE3 hE4
  obtain ⟨hq, hn, hlit, hln, hei, hi⟩ := hlook
  have hheap : (neLitLoopState qbytes n lit ln extra i).heap =
      neLitStartHeap qbytes := rfl
  have hif1 := runIf1False p o F (neLitLoopState qbytes n lit ln extra i)
    n i hF103 hn hi hi8 hlt
  have hif2 := runIf2False p o F (neLitLoopState qbytes n lit ln extra i)
    qbytes i lit hF104 hheap hq hi hlit hi8 hgood
  have hseq := runTask_stmt_seq p o F
    (neLitLoopState qbytes n lit ln extra i) s100 neLitIf1 neLitIf2
    (neLitLoopState qbytes n lit ln extra i)
    (.ex (.normal (neLitLoopState qbytes n lit ln extra i))) hif1 hif2
  simpa [neLitBodyBranch] using hseq

private theorem runIte3True (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (n ln : Nat)
    (hfuel : 103 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hn : Env.lookup st.env 1 = some ⟨1, .scalar (.int false 64 n), .const⟩)
    (hln : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩)
    (hei : Env.lookup st.env 4 = some ⟨4, neLitEiVal, .const⟩)
    (hln8 : ln < 8) (hne : n ≠ ln) :
    runTask p o fuel (.stmt st (.ite s100 neLitCond3 neLitThen3 neLitSkip)) =
      .ex (.returned (.scalar (.bool false))
        { st with heap := neLitHeapWith qbytes ln }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF100 : 100 ≤ F := by omega
  have hF102 : 102 ≤ F := by omega
  have hc := eval_cond3 p o F st n ln hF100 hn hln hln8
  have hct : runTask p o F (.expr st neLitCond3) =
      .ev (.ok (.scalar (.bool true)) st) := by
    simpa [decide_eq_true hne] using hc
  have hbr := runThen3 p o F st qbytes ln hF102 hheap hei hln hln8
  have hite := runTask_stmt_ite_true p o F st s100 neLitCond3
    neLitThen3 neLitSkip _ hct hbr
  exact hite

private theorem runIte3False (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (n ln : Nat)
    (hfuel : 103 ≤ fuel)
    (hn : Env.lookup st.env 1 = some ⟨1, .scalar (.int false 64 n), .const⟩)
    (hln : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩)
    (hln8 : ln < 8) (heq : n = ln) :
    runTask p o fuel (.stmt st (.ite s100 neLitCond3 neLitThen3 neLitSkip)) =
      .ex (.normal st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF100 : 100 ≤ F := by omega
  have hF1 : 1 ≤ F := by omega
  have hc := eval_cond3 p o F st n ln hF100 hn hln hln8
  have hne : ¬ n ≠ ln := by
    intro h; exact h heq
  have hcf : runTask p o F (.expr st neLitCond3) =
      .ev (.ok (.scalar (.bool false)) st) := by
    simpa [decide_eq_false hne] using hc
  have hbr := runSkip p o F st hF1
  have hite := runTask_stmt_ite_false p o F st s100 neLitCond3
    neLitThen3 neLitSkip _ hcf hbr
  exact hite

private theorem runIf3True (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (qbytes : Nat → UInt8) (n ln : Nat)
    (hfuel : 104 ≤ fuel)
    (hheap : st.heap = neLitStartHeap qbytes)
    (hn : Env.lookup st.env 1 = some ⟨1, .scalar (.int false 64 n), .const⟩)
    (hln : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩)
    (hei : Env.lookup st.env 4 = some ⟨4, neLitEiVal, .const⟩)
    (hln8 : ln < 8) (hne : n ≠ ln) :
    runTask p o fuel (.stmt st neLitIf3) =
      .ex (.returned (.scalar (.bool false))
        { st with heap := neLitHeapWith qbytes ln }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF103 : 103 ≤ F := by omega
  have hite := runIte3True p o F st qbytes n ln hF103 hheap hn hln hei
    hln8 hne
  have hseq := runTask_stmt_seq_returned p o F st s100
    (.ite s100 neLitCond3 neLitThen3 neLitSkip) neLitRetTrue
    (.scalar (.bool false)) { st with heap := neLitHeapWith qbytes ln } hite
  simpa [neLitIf3] using hseq

private theorem runIf3False (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (n ln : Nat)
    (hfuel : 104 ≤ fuel)
    (hn : Env.lookup st.env 1 = some ⟨1, .scalar (.int false 64 n), .const⟩)
    (hln : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩)
    (hln8 : ln < 8) (heq : n = ln) :
    runTask p o fuel (.stmt st neLitIf3) =
      .ex (.returned (.scalar (.bool true)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF103 : 103 ≤ F := by omega
  have hite := runIte3False p o F st n ln hF103 hn hln hln8 heq
  have hret := runRetTrue p o F st (by omega)
  have hseq := runTask_stmt_seq p o F st s100
    (.ite s100 neLitCond3 neLitThen3 neLitSkip) neLitRetTrue st
    (.ex (.returned (.scalar (.bool true)) st)) hite hret
  simpa [neLitIf3] using hseq

private theorem runBodyFullReturnN (p : Program) (o : ExternOracle)
    (fuel : Nat) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (extra : Env) (i : Nat)
    (hfuel : 106 ≤ fuel)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none)
    (hi8 : i < 8) (hge : n ≤ i) :
    runTask p o fuel
        (.stmt (neLitLoopState qbytes n lit ln extra i) neLitBodyFull) =
      .ex (.returned (.scalar (.bool false))
        { neLitLoopState qbytes n lit ln extra i with
          heap := neLitHeapWith qbytes i }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF105 : 105 ≤ F := by omega
  have hbb := runBodyBranchReturnN p o F qbytes n lit ln extra i
    hF105 hE0 hE1 hE2 hE3 hE4 hi8 hge
  have hseq := runTask_stmt_seq_returned p o F
    (neLitLoopState qbytes n lit ln extra i) s100 neLitBodyBranch
    neLitContStmt (.scalar (.bool false))
    { neLitLoopState qbytes n lit ln extra i with
      heap := neLitHeapWith qbytes i } hbb
  simpa [neLitBodyFull] using hseq

private theorem runBodyFullReturnByte (p : Program) (o : ExternOracle)
    (fuel : Nat) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (extra : Env) (i : Nat)
    (hfuel : 106 ≤ fuel)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none)
    (hi8 : i < 8) (hlt : ¬ n ≤ i)
    (hbad : (qbytes i).toNat ≠ (lit / 2 ^ (8 * i)) % 256) :
    runTask p o fuel
        (.stmt (neLitLoopState qbytes n lit ln extra i) neLitBodyFull) =
      .ex (.returned (.scalar (.bool false))
        { neLitLoopState qbytes n lit ln extra i with
          heap := neLitHeapWith qbytes i }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF105 : 105 ≤ F := by omega
  have hbb := runBodyBranchReturnByte p o F qbytes n lit ln extra i
    hF105 hE0 hE1 hE2 hE3 hE4 hi8 hlt hbad
  have hseq := runTask_stmt_seq_returned p o F
    (neLitLoopState qbytes n lit ln extra i) s100 neLitBodyBranch
    neLitContStmt (.scalar (.bool false))
    { neLitLoopState qbytes n lit ln extra i with
      heap := neLitHeapWith qbytes i } hbb
  simpa [neLitBodyFull] using hseq

private theorem runBodyFullNormal (p : Program) (o : ExternOracle)
    (fuel : Nat) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (extra : Env) (i : Nat)
    (hfuel : 106 ≤ fuel)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none)
    (hi8 : i < 8) (hlt : ¬ n ≤ i)
    (hgood : (qbytes i).toNat = (lit / 2 ^ (8 * i)) % 256) :
    runTask p o fuel
        (.stmt (neLitLoopState qbytes n lit ln extra i) neLitBodyFull) =
      .ex (.normal (neLitLoopState qbytes n lit ln extra (i + 1))) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF105 : 105 ≤ F := by omega
  have hF102 : 102 ≤ F := by omega
  have hbb := runBodyBranchNormal p o F qbytes n lit ln extra i
    hF105 hE0 hE1 hE2 hE3 hE4 hi8 hlt hgood
  have hcont := runContStmt p o F qbytes n lit ln extra i hF102
    hE0 hE1 hE2 hE3 hE4 hi8
  have hseq := runTask_stmt_seq p o F
    (neLitLoopState qbytes n lit ln extra i) s100 neLitBodyBranch
    neLitContStmt (neLitLoopState qbytes n lit ln extra i)
    (.ex (.normal (neLitLoopState qbytes n lit ln extra (i + 1)))) hbb hcont
  simpa [neLitBodyFull] using hseq

private theorem runThenOuterTrue (p : Program) (o : ExternOracle)
    (D : Nat) (st : State) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (hD : 101 ≤ D)
    (hheap : st.heap = neLitStartHeap qbytes)
    (henv : st.env = neLitParamsVals n lit ln)
    (hln8 : ln < 8)
    (htrue : (neLitWord qbytes &&& neLitMask ln) = lit) :
    runTask p o (D + 4) (.stmt st neLitThenOuter) =
      .ex (.returned (.scalar (.bool true))
        { st with env := neLitFastEnv qbytes n lit ln }) := by
  let wVal : Val := .scalar (.int false 64 (neLitWord qbytes))
  let maskVal : Val := .scalar (.int false 64 (neLitMask ln))
  let st1 : State := { st with env := ⟨5, wVal, .const⟩ :: st.env }
  let st2 : State := { st1 with env := ⟨6, maskVal, .const⟩ :: st1.env }
  have hD100 : 100 ≤ D := by omega
  have hq : Env.lookup st.env 0 = some ⟨0, neLitQVal, .const⟩ := by
    rw [henv]; exact neLitParamsVals_lookup0 n lit ln
  have hwExpr := eval_wExpr p o (D + 3) st qbytes (by omega) hheap hq
  have hln3 : Env.lookup st1.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩ := by
    simp [st1, henv, neLitParamsVals, neLitParams, Env.lookup]
  have hmaskExpr := eval_maskExpr p o (D + 2) st1 ln (by omega) hln3 hln8
  have hst2env : st2.env = neLitFastEnv qbytes n lit ln := by
    simp [st2, st1, henv, neLitFastEnv, neLitFastExtra, neLitParamsVals,
      wVal, maskVal]
  have hw5 : Env.lookup st2.env 5 =
      some ⟨5, .scalar (.int false 64 (neLitWord qbytes)), .const⟩ := by
    rw [hst2env]; exact neLitFastEnv_lookup5 qbytes n lit ln
  have hm6 : Env.lookup st2.env 6 =
      some ⟨6, .scalar (.int false 64 (neLitMask ln)), .const⟩ := by
    rw [hst2env]; exact neLitFastEnv_lookup6 qbytes n lit ln
  have hlit2 : Env.lookup st2.env 2 =
      some ⟨2, .scalar (.int false 64 lit), .const⟩ := by
    rw [hst2env]; exact neLitFastEnv_lookup2 qbytes n lit ln
  have hc := eval_innerCond p o D st2 (neLitWord qbytes) (neLitMask ln) lit
    hD100 hw5 hm6 hlit2
  have hct : runTask p o D (.expr st2 neLitInnerCond) =
      .ev (.ok (.scalar (.bool true)) st2) := by
    simpa [neLitInnerCond, decide_eq_true htrue] using hc
  have hret := runRetTrue p o D st2 hD
  have hite := runTask_stmt_ite_true p o D st2 s100 neLitInnerCond
    neLitRetTrue neLitSkip _ hct hret
  have hinner : runTask p o (D + 2) (.stmt st2 neLitInnerIf) =
      .ex (.returned (.scalar (.bool true)) st2) := by
    rw [show D + 2 = (D + 1) + 1 by omega]
    have hseq := runTask_stmt_seq_returned p o (D + 1) st2 s100
      (.ite s100 neLitInnerCond neLitRetTrue neLitSkip) neLitSkip
      (.scalar (.bool true)) st2 hite
    simpa [neLitInnerIf] using hseq
  have hmaskDecl : runTask p o (D + 3)
      (.stmt st1 (.decl s100 .const 6 Ty.u64 neLitMaskExpr neLitInnerIf)) =
      .ex (.returned (.scalar (.bool true)) st2) := by
    rw [show D + 3 = (D + 2) + 1 by omega]
    exact runTask_stmt_decl p o (D + 2) st1 s100 .const 6 Ty.u64
      neLitMaskExpr neLitInnerIf maskVal st1 _ hmaskExpr hinner
  have hst2eq : st2 = { st with env := neLitFastEnv qbytes n lit ln } := by
    simp [st2, st1, henv, neLitFastEnv, neLitFastExtra, neLitParamsVals,
      wVal, maskVal]
  rw [show D + 4 = (D + 3) + 1 by omega]
  have hwDecl := runTask_stmt_decl p o (D + 3) st s100 .const 5 Ty.u64
    neLitWExpr (.decl s100 .const 6 Ty.u64 neLitMaskExpr neLitInnerIf)
    wVal st _ hwExpr hmaskDecl
  simpa [neLitThenOuter, hst2eq] using hwDecl

private theorem runThenOuterFalse (p : Program) (o : ExternOracle)
    (D : Nat) (st : State) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (hD : 101 ≤ D)
    (hheap : st.heap = neLitStartHeap qbytes)
    (henv : st.env = neLitParamsVals n lit ln)
    (hln8 : ln < 8)
    (hfalse : (neLitWord qbytes &&& neLitMask ln) ≠ lit) :
    runTask p o (D + 4) (.stmt st neLitThenOuter) =
      .ex (.normal { st with env := neLitFastEnv qbytes n lit ln }) := by
  let wVal : Val := .scalar (.int false 64 (neLitWord qbytes))
  let maskVal : Val := .scalar (.int false 64 (neLitMask ln))
  let st1 : State := { st with env := ⟨5, wVal, .const⟩ :: st.env }
  let st2 : State := { st1 with env := ⟨6, maskVal, .const⟩ :: st1.env }
  have hD100 : 100 ≤ D := by omega
  have hq : Env.lookup st.env 0 = some ⟨0, neLitQVal, .const⟩ := by
    rw [henv]; exact neLitParamsVals_lookup0 n lit ln
  have hwExpr := eval_wExpr p o (D + 3) st qbytes (by omega) hheap hq
  have hln3 : Env.lookup st1.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩ := by
    simp [st1, henv, neLitParamsVals, neLitParams, Env.lookup]
  have hmaskExpr := eval_maskExpr p o (D + 2) st1 ln (by omega) hln3 hln8
  have hst2env : st2.env = neLitFastEnv qbytes n lit ln := by
    simp [st2, st1, henv, neLitFastEnv, neLitFastExtra, neLitParamsVals,
      wVal, maskVal]
  have hw5 : Env.lookup st2.env 5 =
      some ⟨5, .scalar (.int false 64 (neLitWord qbytes)), .const⟩ := by
    rw [hst2env]; exact neLitFastEnv_lookup5 qbytes n lit ln
  have hm6 : Env.lookup st2.env 6 =
      some ⟨6, .scalar (.int false 64 (neLitMask ln)), .const⟩ := by
    rw [hst2env]; exact neLitFastEnv_lookup6 qbytes n lit ln
  have hlit2 : Env.lookup st2.env 2 =
      some ⟨2, .scalar (.int false 64 lit), .const⟩ := by
    rw [hst2env]; exact neLitFastEnv_lookup2 qbytes n lit ln
  have hc := eval_innerCond p o D st2 (neLitWord qbytes) (neLitMask ln) lit
    hD100 hw5 hm6 hlit2
  have hcf : runTask p o D (.expr st2 neLitInnerCond) =
      .ev (.ok (.scalar (.bool false)) st2) := by
    simpa [neLitInnerCond, decide_eq_false hfalse] using hc
  have hsk := runSkip p o D st2 (by omega)
  have hite := runTask_stmt_ite_false p o D st2 s100 neLitInnerCond
    neLitRetTrue neLitSkip _ hcf hsk
  have hinner : runTask p o (D + 2) (.stmt st2 neLitInnerIf) =
      .ex (.normal st2) := by
    rw [show D + 2 = (D + 1) + 1 by omega]
    have hsk2 := runSkip p o (D + 1) st2 (by omega)
    have hseq := runTask_stmt_seq p o (D + 1) st2 s100
      (.ite s100 neLitInnerCond neLitRetTrue neLitSkip) neLitSkip st2
      (.ex (.normal st2)) hite hsk2
    simpa [neLitInnerIf] using hseq
  have hmaskDecl : runTask p o (D + 3)
      (.stmt st1 (.decl s100 .const 6 Ty.u64 neLitMaskExpr neLitInnerIf)) =
      .ex (.normal st2) := by
    rw [show D + 3 = (D + 2) + 1 by omega]
    exact runTask_stmt_decl p o (D + 2) st1 s100 .const 6 Ty.u64
      neLitMaskExpr neLitInnerIf maskVal st1 _ hmaskExpr hinner
  have hst2eq : st2 = { st with env := neLitFastEnv qbytes n lit ln } := by
    simp [st2, st1, henv, neLitFastEnv, neLitFastExtra, neLitParamsVals,
      wVal, maskVal]
  rw [show D + 4 = (D + 3) + 1 by omega]
  have hwDecl := runTask_stmt_decl p o (D + 3) st s100 .const 5 Ty.u64
    neLitWExpr (.decl s100 .const 6 Ty.u64 neLitMaskExpr neLitInnerIf)
    wVal st _ hwExpr hmaskDecl
  simpa [neLitThenOuter, hst2eq] using hwDecl

private theorem runOuterIteTrue (p : Program) (o : ExternOracle)
    (D : Nat) (st : State) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (hD : 101 ≤ D)
    (hheap : st.heap = neLitStartHeap qbytes)
    (henv : st.env = neLitParamsVals n lit ln)
    (hln8 : ln < 8) (heq : n = ln)
    (htrue : (neLitWord qbytes &&& neLitMask ln) = lit) :
    runTask p o (D + 6)
        (.stmt st (neLitOuterIte)) =
      .ex (.returned (.scalar (.bool true))
        { st with env := neLitFastEnv qbytes n lit ln }) := by
  have hn : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩ := by
    rw [henv]; exact neLitParamsVals_lookup1 n lit ln
  have hln : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩ := by
    rw [henv]; exact neLitParamsVals_lookup3 n lit ln
  have hc := eval_condOuter p o (D + 5) st n ln (by omega) hn hln hln8
  have hct : runTask p o (D + 5) (.expr st neLitCondOuter) =
      .ev (.ok (.scalar (.bool true)) st) := by
    simpa [decide_eq_true heq] using hc
  have hthen : runTask p o (D + 5) (.stmt st neLitThenOuter) =
      .ex (.returned (.scalar (.bool true))
        { st with env := neLitFastEnv qbytes n lit ln }) := by
    rw [show D + 5 = (D + 1) + 4 by omega]
    exact runThenOuterTrue p o (D + 1) st qbytes n lit ln (by omega)
      hheap henv hln8 htrue
  rw [show D + 6 = (D + 5) + 1 by omega]
  exact runTask_stmt_ite_true p o (D + 5) st s100 neLitCondOuter
    neLitThenOuter neLitSkip _ hct hthen

private theorem runOuterIteInnerFalse (p : Program) (o : ExternOracle)
    (D : Nat) (st : State) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (hD : 101 ≤ D)
    (hheap : st.heap = neLitStartHeap qbytes)
    (henv : st.env = neLitParamsVals n lit ln)
    (hln8 : ln < 8) (heq : n = ln)
    (hfalse : (neLitWord qbytes &&& neLitMask ln) ≠ lit) :
    runTask p o (D + 6)
        (.stmt st (neLitOuterIte)) =
      .ex (.normal { st with env := neLitFastEnv qbytes n lit ln }) := by
  have hn : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩ := by
    rw [henv]; exact neLitParamsVals_lookup1 n lit ln
  have hln : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩ := by
    rw [henv]; exact neLitParamsVals_lookup3 n lit ln
  have hc := eval_condOuter p o (D + 5) st n ln (by omega) hn hln hln8
  have hct : runTask p o (D + 5) (.expr st neLitCondOuter) =
      .ev (.ok (.scalar (.bool true)) st) := by
    simpa [decide_eq_true heq] using hc
  have hthen : runTask p o (D + 5) (.stmt st neLitThenOuter) =
      .ex (.normal { st with env := neLitFastEnv qbytes n lit ln }) := by
    rw [show D + 5 = (D + 1) + 4 by omega]
    exact runThenOuterFalse p o (D + 1) st qbytes n lit ln (by omega)
      hheap henv hln8 hfalse
  rw [show D + 6 = (D + 5) + 1 by omega]
  exact runTask_stmt_ite_true p o (D + 5) st s100 neLitCondOuter
    neLitThenOuter neLitSkip _ hct hthen

private theorem runOuterIteCondFalse (p : Program) (o : ExternOracle)
    (D : Nat) (st : State) (qbytes : Nat → UInt8) (n lit ln : Nat)
    (hD : 101 ≤ D)
    (hheap : st.heap = neLitStartHeap qbytes)
    (henv : st.env = neLitParamsVals n lit ln)
    (hln8 : ln < 8) (hne : n ≠ ln) :
    runTask p o (D + 6)
        (.stmt st (neLitOuterIte)) =
      .ex (.normal st) := by
  have hn : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩ := by
    rw [henv]; exact neLitParamsVals_lookup1 n lit ln
  have hln : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 32 ln), .const⟩ := by
    rw [henv]; exact neLitParamsVals_lookup3 n lit ln
  have hc := eval_condOuter p o (D + 5) st n ln (by omega) hn hln hln8
  have hcf : runTask p o (D + 5) (.expr st neLitCondOuter) =
      .ev (.ok (.scalar (.bool false)) st) := by
    simpa [decide_eq_false hne] using hc
  have hsk := runSkip p o (D + 5) st (by omega)
  rw [show D + 6 = (D + 5) + 1 by omega]
  exact runTask_stmt_ite_false p o (D + 5) st s100 neLitCondOuter
    neLitThenOuter neLitSkip _ hcf hsk

private theorem runTask_stmt_while (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (cond : Expr)
    (cont : Option Expr) (body : Stmt) :
    runTask p o (fuel + 1) (.stmt st (.while s cond cont body)) =
      runTask p o fuel (.loop st cond cont body) := by
  rw [runTask.eq_def]

private theorem runTask_loop_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st)) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      .ex (.normal st) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond]

private theorem runTask_loop_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (v : Val) (st' : State)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o fuel (.stmt st body) =
      .ex (.returned v st')) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

private theorem runTask_loop_normal (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (st' : State)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o fuel (.stmt st body) =
      .ex (.normal st')) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      runTask p o fuel (.loop st' cond none body) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

private theorem runWhileLoop (p : Program) (o : ExternOracle)
    (qbytes : Nat → UInt8) (n lit ln : Nat) (extra : Env)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none)
    (hln8 : ln < 8) :
    ∀ (k i fuel : Nat), i + k = ln → 250 + k ≤ fuel →
      runTask p o fuel
          (.loop (neLitLoopState qbytes n lit ln extra i)
            neLitCondWhile none neLitBodyFull) =
        match neLitLoopOutcome qbytes n lit ln i with
        | some w => .ex (.returned (.scalar (.bool false))
            { neLitLoopState qbytes n lit ln extra w with
              heap := neLitHeapWith qbytes w })
        | none => .ex (.normal (neLitLoopState qbytes n lit ln extra ln)) := by
  intro k
  induction k with
  | zero =>
      intro i fuel hik hfuel
      have hideq : i = ln := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hF100 : 100 ≤ F := by omega
      have hlook := neLitLoopState_lookups qbytes n lit ln extra i
        hE0 hE1 hE2 hE3 hE4
      obtain ⟨_, _, _, hln, _, hi⟩ := hlook
      have hc := eval_condWhile p o F (neLitLoopState qbytes n lit ln extra i)
        i ln hF100 hi hln
      have hnot : ¬ i < ln := by omega
      have hcf : runTask p o F
          (.expr (neLitLoopState qbytes n lit ln extra i) neLitCondWhile) =
          .ev (.ok (.scalar (.bool false))
            (neLitLoopState qbytes n lit ln extra i)) := by
        simpa [decide_eq_false hnot] using hc
      have hstep := runTask_loop_false p o F
        (neLitLoopState qbytes n lit ln extra i) neLitCondWhile
        neLitBodyFull hcf
      have hzeroFuel : ln - i = 0 := by omega
      have hout : neLitLoopOutcome qbytes n lit ln i = none := by
        simp [neLitLoopOutcome, neLitLoopAux, hzeroFuel]
      have hstate : neLitLoopState qbytes n lit ln extra i =
          neLitLoopState qbytes n lit ln extra ln := by
        rw [hideq]
      rw [hout]
      simpa [hstate] using hstep
  | succ k ih =>
      intro i fuel hik hfuel
      have hilt : i < ln := by omega
      have hi8 : i < 8 := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hF250 : 250 + k ≤ F := by omega
      have hF106 : 106 ≤ F := by omega
      have hF100 : 100 ≤ F := by omega
      have hlook := neLitLoopState_lookups qbytes n lit ln extra i
        hE0 hE1 hE2 hE3 hE4
      obtain ⟨hq, hn, hlit, hln, hei, hi⟩ := hlook
      have hc := eval_condWhile p o F (neLitLoopState qbytes n lit ln extra i)
        i ln hF100 hi hln
      have hct : runTask p o F
          (.expr (neLitLoopState qbytes n lit ln extra i) neLitCondWhile) =
          .ev (.ok (.scalar (.bool true))
            (neLitLoopState qbytes n lit ln extra i)) := by
        simpa [decide_eq_true hilt] using hc
      have hsub : ln - i = (ln - (i + 1)) + 1 := by omega
      by_cases hge : n ≤ i
      · have hout : neLitLoopOutcome qbytes n lit ln i = some i := by
          simp [neLitLoopOutcome, neLitLoopAux, hsub, hilt, hge]
        have hbody := runBodyFullReturnN p o F qbytes n lit ln extra i
          hF106 hE0 hE1 hE2 hE3 hE4 hi8 hge
        rw [hout]
        exact runTask_loop_returned p o F
          (neLitLoopState qbytes n lit ln extra i) neLitCondWhile
          neLitBodyFull (.scalar (.bool false))
          { neLitLoopState qbytes n lit ln extra i with
            heap := neLitHeapWith qbytes i } hct hbody
      · by_cases hbad :
            (qbytes i).toNat ≠ (lit / 2 ^ (8 * i)) % 256
        · have hout : neLitLoopOutcome qbytes n lit ln i = some i := by
            simp [neLitLoopOutcome, neLitLoopAux, hsub, hilt, hge, hbad]
          have hbody := runBodyFullReturnByte p o F qbytes n lit ln extra i
            hF106 hE0 hE1 hE2 hE3 hE4 hi8 hge hbad
          rw [hout]
          exact runTask_loop_returned p o F
            (neLitLoopState qbytes n lit ln extra i) neLitCondWhile
            neLitBodyFull (.scalar (.bool false))
            { neLitLoopState qbytes n lit ln extra i with
              heap := neLitHeapWith qbytes i } hct hbody
        · have hgood : (qbytes i).toNat = (lit / 2 ^ (8 * i)) % 256 := by
            by_cases h : (qbytes i).toNat = (lit / 2 ^ (8 * i)) % 256
            · exact h
            · exact absurd h hbad
          have hout : neLitLoopOutcome qbytes n lit ln i =
              neLitLoopOutcome qbytes n lit ln (i + 1) := by
            simp [neLitLoopOutcome, neLitLoopAux, hsub, hilt, hge, hgood]
          have hbody := runBodyFullNormal p o F qbytes n lit ln extra i
            hF106 hE0 hE1 hE2 hE3 hE4 hi8 hge hgood
          have hstep := runTask_loop_normal p o F
            (neLitLoopState qbytes n lit ln extra i) neLitCondWhile
            neLitBodyFull (neLitLoopState qbytes n lit ln extra (i + 1))
            hct hbody
          have hrec := ih (i + 1) F (by omega) hF250
          rw [hout]
          exact hstep.trans hrec

private theorem runDeclIBody (p : Program) (o : ExternOracle)
    (fuel : Nat) (qbytes : Nat → UInt8) (n lit ln : Nat) (extra : Env)
    (hfuel : 260 ≤ fuel)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none)
    (hln8 : ln < 8) :
    runTask p o fuel
        (.stmt (neLitLoopState qbytes n lit ln extra 0) neLitDeclIBody) =
      match neLitLoopOutcome qbytes n lit ln 0 with
      | some w => .ex (.returned (.scalar (.bool false))
          { neLitLoopState qbytes n lit ln extra w with
            heap := neLitHeapWith qbytes w })
      | none =>
          if n = ln then
            .ex (.returned (.scalar (.bool true))
              (neLitLoopState qbytes n lit ln extra ln))
          else
            .ex (.returned (.scalar (.bool false))
              { neLitLoopState qbytes n lit ln extra ln with
                heap := neLitHeapWith qbytes ln }) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF257 : 250 + ln ≤ F - 1 := by omega
  have hF104 : 104 ≤ F := by omega
  have hFstmt : runTask p o F
      (.stmt (neLitLoopState qbytes n lit ln extra 0) neLitWhileStmt) =
      runTask p o (F - 1)
        (.loop (neLitLoopState qbytes n lit ln extra 0)
          neLitCondWhile none neLitBodyFull) := by
    have hsw := runTask_stmt_while p o (F - 1)
      (neLitLoopState qbytes n lit ln extra 0) s100 neLitCondWhile
      none neLitBodyFull
    rw [show F = (F - 1) + 1 by omega]
    exact hsw
  have hwloop := runWhileLoop p o qbytes n lit ln extra
    hE0 hE1 hE2 hE3 hE4 hln8 ln 0 (F - 1) (by omega) hF257
  cases hout : neLitLoopOutcome qbytes n lit ln 0 with
  | some w =>
      simp [hout] at hwloop
      have hwinc : runTask p o F
          (.stmt (neLitLoopState qbytes n lit ln extra 0) neLitWhileStmt) =
          .ex (.returned (.scalar (.bool false))
            { neLitLoopState qbytes n lit ln extra w with
              heap := neLitHeapWith qbytes w }) :=
        hFstmt.trans hwloop
      dsimp only
      exact runTask_stmt_seq_returned p o F
        (neLitLoopState qbytes n lit ln extra 0) s100
        neLitWhileStmt neLitIf3 (.scalar (.bool false))
        { neLitLoopState qbytes n lit ln extra w with
          heap := neLitHeapWith qbytes w } hwinc
  | none =>
      simp [hout] at hwloop
      have hwinc : runTask p o F
          (.stmt (neLitLoopState qbytes n lit ln extra 0) neLitWhileStmt) =
          .ex (.normal (neLitLoopState qbytes n lit ln extra ln)) :=
        hFstmt.trans hwloop
      have hlook := neLitLoopState_lookups qbytes n lit ln extra ln
        hE0 hE1 hE2 hE3 hE4
      obtain ⟨_, hn, _, hln, hei, _⟩ := hlook
      have hheap : (neLitLoopState qbytes n lit ln extra ln).heap =
          neLitStartHeap qbytes := rfl
      dsimp only
      by_cases heq : n = ln
      · have hif3 := runIf3False p o F
          (neLitLoopState qbytes n lit ln extra ln) n ln hF104
          hn hln hln8 heq
        have hseq := runTask_stmt_seq p o F
          (neLitLoopState qbytes n lit ln extra 0) s100
          neLitWhileStmt neLitIf3
          (neLitLoopState qbytes n lit ln extra ln)
          (.ex (.returned (.scalar (.bool true))
            (neLitLoopState qbytes n lit ln extra ln))) hwinc hif3
        have hbranch : (if n = ln then
            TaskRes.ex (Exit.returned (Val.scalar (SVal.bool true))
              (neLitLoopState qbytes n lit ln extra ln))
            else TaskRes.ex (Exit.returned (Val.scalar (SVal.bool false))
              { neLitLoopState qbytes n lit ln extra ln with
                heap := neLitHeapWith qbytes ln })) =
            TaskRes.ex (Exit.returned (Val.scalar (SVal.bool true))
              (neLitLoopState qbytes n lit ln extra ln)) := by
          simp [heq]
        rw [hbranch]
        exact hseq
      · have hif3 := runIf3True p o F
          (neLitLoopState qbytes n lit ln extra ln) qbytes n ln hF104
          hheap hn hln hei hln8 heq
        have hseq := runTask_stmt_seq p o F
          (neLitLoopState qbytes n lit ln extra 0) s100
          neLitWhileStmt neLitIf3
          (neLitLoopState qbytes n lit ln extra ln)
          (.ex (.returned (.scalar (.bool false))
            { neLitLoopState qbytes n lit ln extra ln with
              heap := neLitHeapWith qbytes ln })) hwinc hif3
        have hbranch : (if n = ln then
            TaskRes.ex (Exit.returned (Val.scalar (SVal.bool true))
              (neLitLoopState qbytes n lit ln extra ln))
            else TaskRes.ex (Exit.returned (Val.scalar (SVal.bool false))
              { neLitLoopState qbytes n lit ln extra ln with
                heap := neLitHeapWith qbytes ln })) =
            TaskRes.ex (Exit.returned (Val.scalar (SVal.bool false))
              { neLitLoopState qbytes n lit ln extra ln with
                heap := neLitHeapWith qbytes ln }) := by
          simp [heq]
        rw [hbranch]
        exact hseq

private theorem runDeclI (p : Program) (o : ExternOracle)
    (D : Nat) (qbytes : Nat → UInt8) (n lit ln : Nat) (extra : Env)
    (hD : 300 ≤ D)
    (hE0 : Env.lookup extra 0 = none)
    (hE1 : Env.lookup extra 1 = none)
    (hE2 : Env.lookup extra 2 = none)
    (hE3 : Env.lookup extra 3 = none)
    (hE4 : Env.lookup extra 4 = none)
    (hln8 : ln < 8) :
    runTask p o (D + 4)
        (.stmt { initialState with
          heap := neLitStartHeap qbytes
          env := extra ++ neLitParamsVals n lit ln } neLitDeclI) =
      match neLitLoopOutcome qbytes n lit ln 0 with
      | some w => .ex (.returned (.scalar (.bool false))
          { neLitLoopState qbytes n lit ln extra w with
            heap := neLitHeapWith qbytes w })
      | none =>
          if n = ln then
            .ex (.returned (.scalar (.bool true))
              (neLitLoopState qbytes n lit ln extra ln))
          else
            .ex (.returned (.scalar (.bool false))
              { neLitLoopState qbytes n lit ln extra ln with
                heap := neLitHeapWith qbytes ln }) := by
  let stA : State := { initialState with
    heap := neLitStartHeap qbytes
    env := extra ++ neLitParamsVals n lit ln }
  have hzero32 : (0 : Nat) < 2 ^ 32 := by decide
  have hinitE : evalNeExpr p stA (.intLit s100 Ty.u32 0) =
      some (.scalar (.int false 32 0), stA) := by
    simp [evalNeExpr, Val.ofIntAt?, SVal.ofIntAt?, Ty.u32, hzero32]
  have hinit : runTask p o (D + 3) (.expr stA (.intLit s100 Ty.u32 0)) =
      .ev (.ok (.scalar (.int false 32 0)) stA) := by
    apply runTask_expr_eval'
    · simp [exprDepth]
      try omega
    · exact hinitE
  have hbodyState : ({ stA with
      env := ⟨5, .scalar (.int false 32 0), .var⟩ :: stA.env } : State) =
      neLitLoopState qbytes n lit ln extra 0 := by
    simp [stA, neLitLoopState, neLitEnv, neLitParamsVals]
  have hbody := runDeclIBody p o (D + 3) qbytes n lit ln extra
    (by omega) hE0 hE1 hE2 hE3 hE4 hln8
  rw [show D + 4 = (D + 3) + 1 by omega]
  refine runTask_stmt_decl p o (D + 3) stA s100 .var 5 Ty.u32
    (.intLit s100 Ty.u32 0) neLitDeclIBody
    (.scalar (.int false 32 0)) stA _ hinit ?_
  rw [hbodyState]
  exact hbody

private theorem neLitFunc_params :
    neLitFunc.params =
      [⟨s100, 0, neLitQTy⟩, ⟨s100, 1, Ty.u64⟩, ⟨s100, 2, Ty.u64⟩,
       ⟨s100, 3, Ty.u32⟩, ⟨s100, 4, neLitEiTy⟩] := rfl

private theorem neLit_call_from_body (qbytes : Nat → UInt8)
    (n lit ln : Nat) (b : Bool) (st' : State)
    (hBody : runTask neLitProgram ExternOracle.never 498
      (.stmt (neLitEntryState qbytes n lit ln) neLitOuterIf) =
        .ex (.returned (.scalar (.bool b)) st'))
    (hdefers : st'.defers = []) :
    call neLitProgram ExternOracle.never 500 0
      [neLitQVal, .scalar (.int false 64 n), .scalar (.int false 64 lit),
       .scalar (.int false 32 ln), neLitEiVal]
      (neLitStartState qbytes) =
      .ok (.scalar (.bool b))
        { st' with env := (neLitStartState qbytes).env,
                   defers := (neLitStartState qbytes).defers } := by
  let p : Program := neLitProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := neLitFunc
  let st0 : State := neLitStartState qbytes
  let args : List Val :=
    [neLitQVal, .scalar (.int false 64 n), .scalar (.int false 64 lit),
     .scalar (.int false 32 ln), neLitEiVal]
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params args, defers := [] }
  have hEntryEq : stEntry = neLitEntryState qbytes n lit ln := by
    simp [stEntry, st0, neLitStartState, neLitEntryState, Env.ofParams,
      f, neLitFunc_params, args, neLitQVal, neLitEiVal, neLitParamsVals,
      neLitParams, initialState]
  have hBody' : runTask p o 498 (.stmt stEntry neLitOuterIf) =
      .ex (.returned (.scalar (.bool b)) st') := by
    rw [hEntryEq]
    simpa [p, o] using hBody
  have hStDef : { stEntry with defers := [] } = stEntry := by
    simp [stEntry]
  have hBlockInner : runTask p o 498
      (.stmt { stEntry with defers := [] } f.body) =
      .ex (.returned (.scalar (.bool b)) st') := by
    rw [hStDef, neLitFunc_body_eq]
    exact hBody'
  have hBlock := runTask_stmt_block_returned p o 497 stEntry f.span f.body
    (.scalar (.bool b)) st' hBlockInner hdefers
  have hBlock' : runTask p o 499
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned (.scalar (.bool b)) st') := by
    have hst'eq : { st' with defers := [] } = st' := by
      cases st' with
      | mk env heap defers nextAlloc =>
          simp_all
    simpa [stEntry, hst'eq] using hBlock
  have hfunc : p.func? 0 = some f := by
    have hid : f.id = 0 := rfl
    simp [p, neLitProgram, f, Program.func?, hid]
  have hlen : args.length = f.params.length := by
    have hf : f.params = neLitFunc.params := rfl
    rw [hf]
    simp [args, neLitFunc_params]
  have hty : (Val.scalar (.bool b)).hasTy f.ret = true := by
    have hret : f.ret = .bool := rfl
    rw [hret]
    simp [Val.hasTy, Val.ty?, ty_beq_self]
  have hCallRun := runTask_call_returned p o 499 0 args st0 f
    (.scalar (.bool b)) st' hfunc hlen hBlock' hty
  simp only [call]
  change (runTask neLitProgram ExternOracle.never 500
    (.call 0 [neLitQVal, .scalar (.int false 64 n),
      .scalar (.int false 64 lit), .scalar (.int false 32 ln),
      neLitEiVal] (neLitStartState qbytes))).asRun = _
  have hRun : runTask neLitProgram ExternOracle.never 500
      (.call 0 [neLitQVal, .scalar (.int false 64 n),
        .scalar (.int false 64 lit), .scalar (.int false 32 ln),
        neLitEiVal] (neLitStartState qbytes)) =
      .run (.ok (.scalar (.bool b))
        { st' with env := (neLitStartState qbytes).env,
                   defers := (neLitStartState qbytes).defers }) := by
    simpa [p, o, st0, args] using hCallRun
  rw [hRun]
  rfl

private theorem neLit_fastExtra_none (qbytes : Nat → UInt8) (n lit ln : Nat) :
    Env.lookup (neLitFastExtra qbytes n lit ln) 0 = none ∧
    Env.lookup (neLitFastExtra qbytes n lit ln) 1 = none ∧
    Env.lookup (neLitFastExtra qbytes n lit ln) 2 = none ∧
    Env.lookup (neLitFastExtra qbytes n lit ln) 3 = none ∧
    Env.lookup (neLitFastExtra qbytes n lit ln) 4 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [neLitFastExtra, Env.lookup]

private theorem neLit_empty_none :
    Env.lookup ([] : Env) 0 = none ∧
    Env.lookup ([] : Env) 1 = none ∧
    Env.lookup ([] : Env) 2 = none ∧
    Env.lookup ([] : Env) 3 = none ∧
    Env.lookup ([] : Env) 4 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Env.lookup]

private theorem neLit_restore_state (qbytes : Nat → UInt8) (st : State) (h : Heap)
    (hheap : st.heap = h) (hdef : st.defers = [])
    (hnext : st.nextAlloc = 0) :
    { st with env := (neLitStartState qbytes).env, defers := (neLitStartState qbytes).defers } =
      { initialState with heap := h } := by
  cases st with
  | mk env hp defs na =>
      simp [neLitStartState, initialState] at hheap hdef hnext ⊢
      simp [hheap, hdef, hnext]

/-- The source-encoded `sink.neLit` program denotes the source function on an
eight-byte initialized buffer and an eight-byte `ei` target: it returns whether
the literal matched and writes the differing offset through `ei` on refusal. -/
theorem neLit_program_denotation (qbytes : Nat → UInt8) (n lit ln : Nat)
    (hn : n < 2 ^ 64) (hlit : lit < 2 ^ 64) (hln8 : ln < 8) :
    ∃ v st, call neLitProgram ExternOracle.never 500 0
        [neLitQVal, .scalar (.int false 64 n), .scalar (.int false 64 lit),
         .scalar (.int false 32 ln), neLitEiVal]
        (neLitStartState qbytes) = .ok v st ∧
      v = .scalar (.bool (neLitModel qbytes n lit ln).1) ∧
      st = { initialState with heap :=
        match (neLitModel qbytes n lit ln).2 with
        | none => neLitStartHeap qbytes
        | some w => neLitHeapWith qbytes w } := by
  let entry : State := neLitEntryState qbytes n lit ln
  have henv : entry.env = neLitParamsVals n lit ln := rfl
  have hheap : entry.heap = neLitStartHeap qbytes := rfl
  by_cases heq : n = ln
  · by_cases htrue : (neLitWord qbytes &&& neLitMask ln) = lit
    · -- fast path succeeds
      have hite := runOuterIteTrue neLitProgram ExternOracle.never 491
        entry qbytes n lit ln (by omega) hheap henv hln8 heq htrue
      rw [show 491 + 6 = 497 by omega] at hite
      have hseq := runTask_stmt_seq_returned neLitProgram ExternOracle.never
        497 entry s100 neLitOuterIte neLitDeclI
        (.scalar (.bool true))
        { entry with env := neLitFastEnv qbytes n lit ln } hite
      let st' : State := { entry with env := neLitFastEnv qbytes n lit ln }
      have hst' : runTask neLitProgram ExternOracle.never 498
          (.stmt entry neLitOuterIf) =
          .ex (.returned (.scalar (.bool true)) st') := by
        simpa [neLitOuterIf, neLitOuterIte, st'] using hseq
      have hdefers : st'.defers = [] := rfl
      have hcall := neLit_call_from_body qbytes n lit ln true st' hst' hdefers
      refine ⟨.scalar (.bool true),
        { st' with env := (neLitStartState qbytes).env, defers := (neLitStartState qbytes).defers },
        hcall, ?_, ?_⟩
      · simp [neLitModel, heq, htrue]
      · have hmodel : neLitModel qbytes n lit ln = (true, none) := by
          simp [neLitModel, heq, htrue]
        rw [hmodel]
        simp only
        rw [neLit_restore_state qbytes st' (neLitStartHeap qbytes)
          (by simp [st', entry, neLitEntryState]) rfl rfl]
    · -- fast path falls through; then runs declI with fastExtra env
      have hnotFast : (neLitWord qbytes &&& neLitMask ln) ≠ lit := htrue
      obtain ⟨hE0, hE1, hE2, hE3, hE4⟩ :=
        neLit_fastExtra_none qbytes n lit ln
      let stFast : State := { entry with env := neLitFastEnv qbytes n lit ln }
      have hite0 := runOuterIteInnerFalse neLitProgram ExternOracle.never 491
        entry qbytes n lit ln (by omega) hheap henv hln8 heq hnotFast
      rw [show 491 + 6 = 497 by omega] at hite0
      let stDecl : State := { initialState with
        heap := neLitStartHeap qbytes
        env := neLitFastExtra qbytes n lit ln ++ neLitParamsVals n lit ln }
      have hstFastEq : stFast = stDecl := by
        simp [stFast, stDecl, entry, neLitEntryState, neLitFastEnv,
          initialState]
      have hite : runTask neLitProgram ExternOracle.never 497
          (.stmt entry neLitOuterIte) = .ex (.normal stDecl) := by
        have h : runTask neLitProgram ExternOracle.never 497
            (.stmt entry neLitOuterIte) = .ex (.normal stFast) := by
          simpa [neLitOuterIte, stFast] using hite0
        simpa [hstFastEq] using h
      have hdeclI0 := runDeclI neLitProgram ExternOracle.never 493
        qbytes n lit ln (neLitFastExtra qbytes n lit ln) (by omega)
        hE0 hE1 hE2 hE3 hE4 hln8
      rw [show 493 + 4 = 497 by omega] at hdeclI0
      cases hout : neLitLoopOutcome qbytes n lit ln 0 with
      | some w =>
          simp [hout] at hdeclI0
          have hout' : neLitLoopOutcome qbytes ln lit ln 0 = some w := by
            simpa [heq] using hout
          let stW : State :=
            { neLitLoopState qbytes n lit ln
                (neLitFastExtra qbytes n lit ln) w with
              heap := neLitHeapWith qbytes w }
          have hdecl : runTask neLitProgram ExternOracle.never 497
              (.stmt stDecl neLitDeclI) = .ex (.returned (.scalar (.bool false)) stW) := by
            simpa [stW, stDecl] using hdeclI0
          have hseq := runTask_stmt_seq neLitProgram ExternOracle.never 497
            entry s100 neLitOuterIte neLitDeclI stDecl
            (.ex (.returned (.scalar (.bool false)) stW)) hite hdecl
          have hBody : runTask neLitProgram ExternOracle.never 498
              (.stmt entry neLitOuterIf) =
              .ex (.returned (.scalar (.bool false)) stW) := by
            simpa [neLitOuterIf, neLitOuterIte] using hseq
          have hdefers : stW.defers = [] := by
            simp [stW, neLitLoopState, initialState]
          have hcall := neLit_call_from_body qbytes n lit ln false stW hBody hdefers
          refine ⟨.scalar (.bool false),
            { stW with env := (neLitStartState qbytes).env, defers := (neLitStartState qbytes).defers },
            hcall, ?_, ?_⟩
          · simp [neLitModel, heq, hnotFast, hout']
          · have hmodel : neLitModel qbytes n lit ln = (false, some w) := by
              simp [neLitModel, heq, hnotFast, hout']
            rw [hmodel]
            simp only
            rw [neLit_restore_state qbytes stW (neLitHeapWith qbytes w)
              (by simp [stW]) hdefers
              (by simp [stW, neLitLoopState, initialState])]
      | none =>
          simp [hout] at hdeclI0
          rw [if_pos heq] at hdeclI0
          have hout' : neLitLoopOutcome qbytes ln lit ln 0 = none := by
            simpa [heq] using hout
          let stL : State :=
            neLitLoopState qbytes n lit ln (neLitFastExtra qbytes n lit ln) ln
          have hdecl : runTask neLitProgram ExternOracle.never 497
              (.stmt stDecl neLitDeclI) = .ex (.returned (.scalar (.bool true)) stL) := by
            simpa [stL, stDecl] using hdeclI0
          have hseq := runTask_stmt_seq neLitProgram ExternOracle.never 497
            entry s100 neLitOuterIte neLitDeclI stDecl
            (.ex (.returned (.scalar (.bool true)) stL)) hite hdecl
          have hBody : runTask neLitProgram ExternOracle.never 498
              (.stmt entry neLitOuterIf) =
              .ex (.returned (.scalar (.bool true)) stL) := by
            simpa [neLitOuterIf, neLitOuterIte] using hseq
          have hdefers : stL.defers = [] := by
            simp [stL, neLitLoopState, initialState]
          have hcall := neLit_call_from_body qbytes n lit ln true stL hBody hdefers
          refine ⟨.scalar (.bool true),
            { stL with env := (neLitStartState qbytes).env, defers := (neLitStartState qbytes).defers },
            hcall, ?_, ?_⟩
          · simp [neLitModel, heq, hnotFast, hout']
          · have hmodel : neLitModel qbytes n lit ln = (true, none) := by
              simp [neLitModel, heq, hnotFast, hout']
            rw [hmodel]
            simp only
            rw [neLit_restore_state qbytes stL (neLitStartHeap qbytes)
              (by simp [stL, neLitLoopState]) hdefers
              (by simp [stL, neLitLoopState, initialState])]
  · have hne : n ≠ ln := heq
    have hite0 := runOuterIteCondFalse neLitProgram ExternOracle.never 491
      entry qbytes n lit ln (by omega) hheap henv hln8 hne
    rw [show 491 + 6 = 497 by omega] at hite0
    let stDecl : State := { initialState with
      heap := neLitStartHeap qbytes
      env := ([] : Env) ++ neLitParamsVals n lit ln }
    have hentryDecl : entry = stDecl := by
      simp [entry, stDecl, neLitEntryState, initialState]
    have hite : runTask neLitProgram ExternOracle.never 497
        (.stmt entry neLitOuterIte) = .ex (.normal stDecl) := by
      have h : runTask neLitProgram ExternOracle.never 497
          (.stmt entry neLitOuterIte) = .ex (.normal entry) := by
        simpa [neLitOuterIte] using hite0
      simpa [hentryDecl] using h
    obtain ⟨hE0, hE1, hE2, hE3, hE4⟩ := neLit_empty_none
    have hdeclI0 := runDeclI neLitProgram ExternOracle.never 493
      qbytes n lit ln ([] : Env) (by omega) hE0 hE1 hE2 hE3 hE4 hln8
    rw [show 493 + 4 = 497 by omega] at hdeclI0
    cases hout : neLitLoopOutcome qbytes n lit ln 0 with
    | some w =>
        simp [hout] at hdeclI0
        let stW : State :=
          { neLitLoopState qbytes n lit ln ([] : Env) w with
            heap := neLitHeapWith qbytes w }
        have hdecl : runTask neLitProgram ExternOracle.never 497
            (.stmt stDecl neLitDeclI) = .ex (.returned (.scalar (.bool false)) stW) := by
          simpa [stW, stDecl] using hdeclI0
        have hseq := runTask_stmt_seq neLitProgram ExternOracle.never 497
          entry s100 neLitOuterIte neLitDeclI stDecl
          (.ex (.returned (.scalar (.bool false)) stW)) hite hdecl
        have hBody : runTask neLitProgram ExternOracle.never 498
            (.stmt entry neLitOuterIf) =
            .ex (.returned (.scalar (.bool false)) stW) := by
          simpa [neLitOuterIf, neLitOuterIte] using hseq
        have hdefers : stW.defers = [] := by
          simp [stW, neLitLoopState, initialState]
        have hcall := neLit_call_from_body qbytes n lit ln false stW hBody hdefers
        refine ⟨.scalar (.bool false),
          { stW with env := (neLitStartState qbytes).env, defers := (neLitStartState qbytes).defers },
          hcall, ?_, ?_⟩
        · simp [neLitModel, hne, hout]
        · have hmodel : neLitModel qbytes n lit ln = (false, some w) := by
            simp [neLitModel, hne, hout]
          rw [hmodel]
          simp only
          rw [neLit_restore_state qbytes stW (neLitHeapWith qbytes w)
            (by simp [stW]) hdefers
            (by simp [stW, neLitLoopState, initialState])]
    | none =>
        simp [hout, hne] at hdeclI0
        let stL : State :=
          { neLitLoopState qbytes n lit ln ([] : Env) ln with
            heap := neLitHeapWith qbytes ln }
        have hdecl : runTask neLitProgram ExternOracle.never 497
            (.stmt stDecl neLitDeclI) = .ex (.returned (.scalar (.bool false)) stL) := by
          simpa [stL, stDecl] using hdeclI0
        have hseq := runTask_stmt_seq neLitProgram ExternOracle.never 497
          entry s100 neLitOuterIte neLitDeclI stDecl
          (.ex (.returned (.scalar (.bool false)) stL)) hite hdecl
        have hBody : runTask neLitProgram ExternOracle.never 498
            (.stmt entry neLitOuterIf) =
            .ex (.returned (.scalar (.bool false)) stL) := by
          simpa [neLitOuterIf, neLitOuterIte] using hseq
        have hdefers : stL.defers = [] := by
          simp [stL, neLitLoopState, initialState]
        have hcall := neLit_call_from_body qbytes n lit ln false stL hBody hdefers
        refine ⟨.scalar (.bool false),
          { stL with env := (neLitStartState qbytes).env, defers := (neLitStartState qbytes).defers },
          hcall, ?_, ?_⟩
        · simp [neLitModel, hne, hout]
        · have hmodel : neLitModel qbytes n lit ln = (false, some ln) := by
            simp [neLitModel, hne, hout]
          rw [hmodel]
          simp only
          rw [neLit_restore_state qbytes stL (neLitHeapWith qbytes ln)
            (by simp [stL]) hdefers
            (by simp [stL, neLitLoopState, initialState])]

theorem neLit_program_wf : neLitProgram.wf = true := by
  decide

#print axioms neLit_program_wf
#print axioms neLit_program_denotation

end Zjson.Theory.ZigSubset.SourceClosure
