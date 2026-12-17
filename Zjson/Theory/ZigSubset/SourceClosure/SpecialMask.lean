/-
Source model, well-formedness, denotation, and non-vacuity witnesses for the
shipped `specialMask` slice (`python/src/zigolean_fused_ext.zig:108-113`).

The source function compares a 32-lane `u8` vector lane-wise against the quote
and backslash bytes and against the control-byte bound, ORs the three boolean
vectors, and bitcasts the result to `u32` with lane 0 as bit 0.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 10000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

private abbrev s100 : Span := ⟨0, 100⟩

/-- The source model of `specialMask`: lane `i` contributes `2 ^ i` when byte
`v i` is a quote, a backslash, or a control byte below `0x20`. -/
def specialMaskModel (v : Nat → UInt8) : Nat :=
  ((List.range 32).map fun i =>
    if (v i).toNat = 0x22 ∨ (v i).toNat = 0x5C ∨ (v i).toNat < 0x20
    then 2 ^ i else 0).sum

/-- The Z0 vector argument corresponding to a byte function `v`. -/
def specialMaskArg (v : Nat → UInt8) : Val :=
  .vector Ty.u8
    ((List.range 32).map fun i =>
      .scalar (.int false 8 (v i).toNat))

private def maskLanes (v : Nat → UInt8) : List Val :=
  (List.range 32).map fun i => .scalar (.int false 8 (v i).toNat)

private def maskBoolLanes (f : Nat → Bool) : List Val :=
  (List.range 32).map fun i => .scalar (.bool (f i))

private def maskPred (v : Nat → UInt8) (i : Nat) : Bool :=
  (decide ((v i).toNat = 0x22) || decide ((v i).toNat = 0x5C)) ||
    decide ((v i).toNat < 0x20)

private theorem maskPred_eq (v : Nat → UInt8) (i : Nat) :
    maskPred v i =
      decide ((v i).toNat = 0x22 ∨ (v i).toNat = 0x5C ∨ (v i).toNat < 0x20) := by
  unfold maskPred
  by_cases h1 : (v i).toNat = 0x22 <;>
    by_cases h2 : (v i).toNat = 0x5C <;>
    by_cases h3 : (v i).toNat < 0x20 <;>
    simp [h1, h2, h3]

/-- The model mask fits in 32 bits. -/
theorem specialMaskModel_lt (v : Nat → UInt8) :
    specialMaskModel v < 2 ^ 32 := by
  have hsum_le : ∀ (f : Nat → Nat) (n : Nat),
      (∀ i < n, f i ≤ 2 ^ i) →
      ((List.range n).map f).sum ≤ 2 ^ n - 1 := by
    intro f n hf
    induction n with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
        have hk := ih (fun i hi => hf i (by omega))
        have hkk : f k ≤ 2 ^ k := hf k (by omega)
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
          rw [Nat.pow_succ]
          omega
        have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hsub : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
          rw [hpow]
          omega
        rw [hsub]
        omega
  unfold specialMaskModel
  have hf : ∀ i < 32,
      (if (v i).toNat = 0x22 ∨ (v i).toNat = 0x5C ∨ (v i).toNat < 0x20
       then 2 ^ i else 0) ≤ 2 ^ i := by
    intro i hi
    by_cases h : (v i).toNat = 0x22 ∨ (v i).toNat = 0x5C ∨ (v i).toNat < 0x20
    · simp [h]
    · simp [h]
  have hle := hsum_le _ 32 hf
  have hpos : 1 ≤ 2 ^ 32 := Nat.one_le_two_pow
  omega

/-! ## List and value helpers -/

private theorem ofIntAt_u8 (n : Nat) (hn : n < 2 ^ 8) :
    Val.ofIntAt? Ty.u8 n = some (.scalar (.int false 8 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, hn]

private theorem replicate_eq_map_range_val (n : Nat) (a : Val) :
    List.replicate n a = (List.range n).map (fun _ => a) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      simp [List.replicate_succ, ih]

private theorem zip_map_range (n : Nat) (f g : Nat → Val) :
    ((List.range n).map f).zip ((List.range n).map g) =
      (List.range n).map (fun i => (f i, g i)) := by
  induction n generalizing f g with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def,
        ih (fun i => f (Nat.succ i)) (fun i => g (Nat.succ i))]

private theorem zip_map_range_replicate (n : Nat) (f : Nat → Val) (a : Val) :
    ((List.range n).map f).zip (List.replicate n a) =
      (List.range n).map (fun i => (f i, a)) := by
  rw [replicate_eq_map_range_val]
  exact zip_map_range n f (fun _ => a)

private theorem mapM_range_map (n : Nat) (q : Nat → Val × Val)
    (h : Val × Val → Option Val) (out : Nat → Val)
    (hh : ∀ i < n, h (q i) = some (out i)) :
    ((List.range n).map q).mapM h = some ((List.range n).map out) := by
  induction n generalizing q out with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      rw [List.map_cons]
      have htailMap : ((List.range k).map Nat.succ).map q =
          (List.range k).map (fun i => q (Nat.succ i)) := by
        rw [List.map_map]
        rfl
      rw [htailMap]
      have h0 := hh 0 (by omega)
      have htail : ∀ i < k,
          h (q (Nat.succ i)) = some (out (Nat.succ i)) := by
        intro i hi
        exact hh (Nat.succ i) (by omega)
      have ih' := ih (fun i => q (Nat.succ i))
        (fun i => out (Nat.succ i)) htail
      simp only [List.mapM_cons, List.map_cons, h0, ih', Option.bind_some]
      simp

private theorem vectorLaneMap2_bitOr_bool (n : Nat) (f g : Nat → Bool) :
    vectorLaneMap2 (vectorBitLane .bitOr)
      ((List.range n).map fun i => Val.scalar (.bool (f i)))
      ((List.range n).map fun i => Val.scalar (.bool (g i))) =
    some ((List.range n).map fun i => Val.scalar (.bool (f i || g i))) := by
  unfold vectorLaneMap2
  have hlen :
      ((List.range n).map fun i => Val.scalar (.bool (f i))).length =
      ((List.range n).map fun i => Val.scalar (.bool (g i))).length := by simp
  simp only [hlen, if_true]
  rw [zip_map_range n (fun i => Val.scalar (.bool (f i)))
    (fun i => Val.scalar (.bool (g i)))]
  apply mapM_range_map n
    (fun i => (Val.scalar (.bool (f i)), Val.scalar (.bool (g i))))
    (fun p => vectorBitLane .bitOr p.1 p.2)
    (fun i => Val.scalar (.bool (f i || g i)))
  intro i hi
  simp [vectorBitLane]

private theorem vectorLaneMap2_lt_u8 (n : Nat) (g : Nat → Nat) (c : Nat) :
    vectorLaneMap2 (vectorCmpLane .lt)
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i)))
      (List.replicate n (Val.scalar (.int false 8 c))) =
    some ((List.range n).map fun i => Val.scalar (.bool (decide (g i < c)))) := by
  unfold vectorLaneMap2
  have hlen :
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i))).length =
      (List.replicate n (Val.scalar (.int false 8 c))).length := by simp
  simp only [hlen, if_true]
  rw [zip_map_range_replicate n (fun i => Val.scalar (.int false 8 (g i)))
    (Val.scalar (.int false 8 c))]
  apply mapM_range_map n
    (fun i => (Val.scalar (.int false 8 (g i)), Val.scalar (.int false 8 c)))
    (fun p => vectorCmpLane .lt p.1 p.2)
    (fun i => Val.scalar (.bool (decide (g i < c))))
  intro i hi
  simp [vectorCmpLane, Val.asNat?]

private theorem vectorBoolNatAux_range_bool (offset n : Nat) (f : Nat → Bool) :
    vectorBoolNatAux offset ((List.range n).map (fun i => Val.scalar (.bool (f i)))) =
      some (((List.range n).map fun i => if f i then 2 ^ (offset + i) else 0).sum) := by
  induction n generalizing offset f with
  | zero => simp [vectorBoolNatAux]
  | succ k ih =>
      have hmapL :
          ((List.range (k + 1)).map (fun i => Val.scalar (.bool (f i)))) =
          Val.scalar (.bool (f 0)) ::
            ((List.range k).map fun i => Val.scalar (.bool (f (i + 1)))) := by
        rw [List.range_succ_eq_map]
        simp [List.map_map, Function.comp_def]
      have hsumR :
          ((List.range (k + 1)).map
            (fun i => if f i then 2 ^ (offset + i) else 0)).sum =
          (if f 0 then 2 ^ offset else 0) +
            ((List.range k).map
              (fun i => if f (i + 1) then 2 ^ (offset + (i + 1)) else 0)).sum := by
        rw [List.range_succ_eq_map]
        simp [List.map_map, Function.comp_def]
      have hih := ih (offset + 1) (fun i => f (i + 1))
      have htailEq :
          ((List.range k).map
            (fun i => if f (i + 1) then 2 ^ (offset + (i + 1)) else 0)) =
          ((List.range k).map
            (fun i => if f (i + 1) then 2 ^ (offset + 1 + i) else 0)) := by
        apply List.map_congr_left
        intro i hi
        have hp : offset + (i + 1) = offset + 1 + i := by omega
        rw [hp]
      rw [hmapL, hsumR]
      simp only [vectorBoolNatAux]
      rw [hih]
      cases f 0 <;> simp [htailEq]

private theorem vectorBoolNat_maskEqLanes (v : Nat → UInt8) :
    vectorBoolNat (maskBoolLanes (maskPred v)) = some (specialMaskModel v) := by
  unfold maskBoolLanes
  rw [show vectorBoolNat
      ((List.range 32).map fun i => Val.scalar (.bool (maskPred v i))) =
      vectorBoolNatAux 0
        ((List.range 32).map fun i => Val.scalar (.bool (maskPred v i))) from rfl]
  rw [vectorBoolNatAux_range_bool 0 32 (maskPred v)]
  have hsum : ((List.range 32).map
      fun i => if maskPred v i then 2 ^ (0 + i) else 0).sum =
      specialMaskModel v := by
    unfold specialMaskModel
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [maskPred_eq v i]
    by_cases h : ((v i).toNat = 0x22 ∨ (v i).toNat = 0x5C ∨ (v i).toNat < 0x20)
    · simp [h]
    · simp [h]
  rw [hsum]

/-! ## Small-step evaluation helpers -/

private theorem runTask_stmt_decl (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (m : Mutability) (x : LocalId) (ty : Ty)
    (init : Expr) (body : Stmt) (v : Val) (st' : State)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) =
      runTask p o fuel (.stmt { st' with env := ⟨x, v, m⟩ :: st'.env } body) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit]

private theorem runTask_expr_splatLitCast (p : Program) (o : ExternOracle)
    (s : Span) (lanes : Nat) (elem : Ty) (lit : Nat) (va : Val)
    (st : State) (B : Nat)
    (hlit : Val.ofIntAt? elem lit = some va)
    (hty : va.hasTy elem = true) :
    runTask p o (B + 4) (.expr st
      (.cast s .ascribe (.vector lanes elem)
        (.builtin s (.vector lanes elem) .splat [.intLit s elem lit]))) =
      .ev (.ok (.vector elem (List.replicate lanes va)) st) := by
  have hInt : runTask p o (B + 1) (.expr st (.intLit s elem lit)) =
      .ev (.ok va st) :=
    runTask_expr_intLit p o B st s elem lit va hlit
  have hSplat : runTask p o (B + 3)
      (.expr st (.builtin s (.vector lanes elem) .splat [.intLit s elem lit])) =
      .ev (.ok (.vector elem (List.replicate lanes va)) st) :=
    runTask_expr_splat p o (B + 1) st s lanes elem (.intLit s elem lit) va st hInt hty
  have hCast : runTask p o (B + 4)
      (.expr st (.cast s .ascribe (.vector lanes elem)
        (.builtin s (.vector lanes elem) .splat [.intLit s elem lit]))) =
      .ev (.ok (.vector elem (List.replicate lanes va)) st) := by
    have hself : (Ty.vector lanes elem == Ty.vector lanes elem) = true :=
      ty_beq_self _
    rw [show B + 4 = (B + 3) + 1 by omega, runTask.eq_def]
    simp [evalThen, TaskRes.asEval, hSplat, evalCast, Val.hasTy, Val.ty?,
      List.length_replicate, hself]
  exact hCast

private theorem runTask_expr_eqSplat (p : Program) (o : ExternOracle)
    (s : Span) (v : Nat → UInt8) (lit : Nat) (st : State) (B : Nat)
    (hb : Env.lookup st.env 0 = some ⟨0, specialMaskArg v, .const⟩)
    (hlit : lit < 2 ^ 8) :
    runTask p o (B + 5) (.expr st
      (.binop s (.vector 32 .bool) .eq
        (.local s 0 (.vector 32 Ty.u8))
        (.cast s .ascribe (.vector 32 Ty.u8)
          (.builtin s (.vector 32 Ty.u8) .splat [.intLit s Ty.u8 lit])))) =
      .ev (.ok (.vector .bool (maskBoolLanes fun i => decide ((v i).toNat = lit))) st) := by
  have hlocal : runTask p o (B + 4)
      (.expr st (.local s 0 (.vector 32 Ty.u8))) =
      .ev (.ok (specialMaskArg v) st) := by
    have h := runTask_expr_local p o (B + 3) st s 0 (.vector 32 Ty.u8)
      ⟨0, specialMaskArg v, .const⟩ hb
    simpa using h
  have hlitEq := ofIntAt_u8 lit hlit
  have htylit : (Val.scalar (.int false 8 lit)).hasTy Ty.u8 = true := by
    simp [Val.hasTy, Val.ty?, ty_beq_self]
  have hcast := runTask_expr_splatLitCast p o s 32 Ty.u8 lit
    (.scalar (.int false 8 lit)) st B hlitEq htylit
  have harg : specialMaskArg v = .vector Ty.u8 (maskLanes v) := rfl
  have hlen : (maskLanes v).length =
      (List.replicate 32 (Val.scalar (.int false 8 lit))).length := by
    simp [maskLanes]
  have hbin : evalBin .eq (specialMaskArg v)
      (.vector Ty.u8 (List.replicate 32 (Val.scalar (.int false 8 lit)))) =
      .ok (.vector .bool (maskBoolLanes fun i => decide ((v i).toNat = lit))) := by
    rw [harg]
    have he : (Ty.u8 == Ty.u8) = true := ty_beq_self Ty.u8
    have h := evalBin_vector_eq Ty.u8 Ty.u8 (maskLanes v)
      (List.replicate 32 (Val.scalar (.int false 8 lit))) he hlen
    rw [h]
    congr 1
  have hres := runTask_expr_binop p o (B + 4) st s (.vector 32 .bool) .eq
    (.local s 0 (.vector 32 Ty.u8))
    (.cast s .ascribe (.vector 32 Ty.u8)
      (.builtin s (.vector 32 Ty.u8) .splat [.intLit s Ty.u8 lit]))
    (specialMaskArg v)
    (.vector Ty.u8 (List.replicate 32 (Val.scalar (.int false 8 lit))))
    (.vector .bool (maskBoolLanes fun i => decide ((v i).toNat = lit)))
    hlocal hcast hbin
  simpa using hres

private theorem runTask_expr_ltSplat (p : Program) (o : ExternOracle)
    (s : Span) (v : Nat → UInt8) (lit : Nat) (st : State) (B : Nat)
    (hb : Env.lookup st.env 0 = some ⟨0, specialMaskArg v, .const⟩)
    (hlit : lit < 2 ^ 8) :
    runTask p o (B + 5) (.expr st
      (.binop s (.vector 32 .bool) .lt
        (.local s 0 (.vector 32 Ty.u8))
        (.cast s .ascribe (.vector 32 Ty.u8)
          (.builtin s (.vector 32 Ty.u8) .splat [.intLit s Ty.u8 lit])))) =
      .ev (.ok (.vector .bool (maskBoolLanes fun i => decide ((v i).toNat < lit))) st) := by
  have hlocal : runTask p o (B + 4)
      (.expr st (.local s 0 (.vector 32 Ty.u8))) =
      .ev (.ok (specialMaskArg v) st) := by
    have h := runTask_expr_local p o (B + 3) st s 0 (.vector 32 Ty.u8)
      ⟨0, specialMaskArg v, .const⟩ hb
    simpa using h
  have hlitEq := ofIntAt_u8 lit hlit
  have htylit : (Val.scalar (.int false 8 lit)).hasTy Ty.u8 = true := by
    simp [Val.hasTy, Val.ty?, ty_beq_self]
  have hcast := runTask_expr_splatLitCast p o s 32 Ty.u8 lit
    (.scalar (.int false 8 lit)) st B hlitEq htylit
  have harg : specialMaskArg v = .vector Ty.u8 (maskLanes v) := rfl
  have hmap : vectorLaneMap2 (vectorCmpLane .lt) (maskLanes v)
      (List.replicate 32 (Val.scalar (.int false 8 lit))) =
      some (maskBoolLanes fun i => decide ((v i).toNat < lit)) := by
    unfold maskLanes maskBoolLanes
    exact vectorLaneMap2_lt_u8 32 (fun i => (v i).toNat) lit
  have hlen : (maskLanes v).length =
      (List.replicate 32 (Val.scalar (.int false 8 lit))).length := by
    simp [maskLanes]
  have hbin : evalBin .lt (specialMaskArg v)
      (.vector Ty.u8 (List.replicate 32 (Val.scalar (.int false 8 lit)))) =
      .ok (.vector .bool (maskBoolLanes fun i => decide ((v i).toNat < lit))) := by
    rw [harg]
    have he : (Ty.u8 == Ty.u8) = true := ty_beq_self Ty.u8
    have h := evalBin_vector_cmp .lt (Or.inl rfl) Ty.u8 Ty.u8
      (maskLanes v) (List.replicate 32 (Val.scalar (.int false 8 lit)))
      (maskBoolLanes fun i => decide ((v i).toNat < lit))
      he hlen hmap
    exact h
  have hres := runTask_expr_binop p o (B + 4) st s (.vector 32 .bool) .lt
    (.local s 0 (.vector 32 Ty.u8))
    (.cast s .ascribe (.vector 32 Ty.u8)
      (.builtin s (.vector 32 Ty.u8) .splat [.intLit s Ty.u8 lit]))
    (specialMaskArg v)
    (.vector Ty.u8 (List.replicate 32 (Val.scalar (.int false 8 lit))))
    (.vector .bool (maskBoolLanes fun i => decide ((v i).toNat < lit)))
    hlocal hcast hbin
  simpa using hres

/-! ## Well-formedness and denotation -/

theorem specialMask_program_wf :
    specialMaskProgram.wf = true := by
  decide

private theorem specialMaskFunc_call_aux
    (p : Program) (o : ExternOracle) (fid : Nat) (f : Func)
    (hfunc : p.func? fid = some f)
    (hparams : f.params = specialMaskFunc.params)
    (hfret : f.ret = specialMaskFunc.ret)
    (hbody : f.body = specialMaskFunc.body)
    (v : Nat → UInt8) (st : State) (K : Nat) :
    runTask p o (K + 64) (.call fid [specialMaskArg v] st) =
      .run (.ok (.scalar (.int false 32 (specialMaskModel v))) st) := by
  let s : Span := s100
  let arg : Val := specialMaskArg v
  let qlanes : List Val := maskBoolLanes fun i => decide ((v i).toNat = 0x22)
  let blanes : List Val := maskBoolLanes fun i => decide ((v i).toNat = 0x5C)
  let clanes : List Val := maskBoolLanes fun i => decide ((v i).toNat < 0x20)
  let v1 : Val := .vector .bool qlanes
  let v2 : Val := .vector .bool blanes
  let v3 : Val := .vector .bool clanes
  let v12 : Val := .vector .bool
    (maskBoolLanes fun i => decide ((v i).toNat = 0x22) ||
      decide ((v i).toNat = 0x5C))
  let v123 : Val := .vector .bool (maskBoolLanes (maskPred v))
  let result : Val := .scalar (.int false 32 (specialMaskModel v))
  let stP : State :=
    { st with env := Env.ofParams f.params [arg], defers := [] }
  let st1 : State := { stP with env := ⟨1, v1, .const⟩ :: stP.env }
  let st2 : State := { st1 with env := ⟨2, v2, .const⟩ :: st1.env }
  let st3 : State := { st2 with env := ⟨3, v3, .const⟩ :: st2.env }
  have h0 : Env.lookup stP.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stP, Env.ofParams, hparams, specialMaskFunc, Env.lookup, arg]
  have h01 : Env.lookup st1.env 0 = some ⟨0, arg, .const⟩ := by
    simp [st1, Env.lookup, h0]
  have h02 : Env.lookup st2.env 0 = some ⟨0, arg, .const⟩ := by
    simp [st2, Env.lookup, h01]
  have hb1 : Env.lookup st3.env 1 = some ⟨1, v1, .const⟩ := by
    simp [st3, st2, st1, Env.lookup]
  have hb2 : Env.lookup st3.env 2 = some ⟨2, v2, .const⟩ := by
    simp [st3, st2, Env.lookup]
  have hb3 : Env.lookup st3.env 3 = some ⟨3, v3, .const⟩ := by
    simp [st3, Env.lookup]
  have hinit1 : runTask p o (K + 61) (.expr stP
      (.binop s (.vector 32 .bool) .eq
        (.local s 0 (.vector 32 Ty.u8))
        (.cast s .ascribe (.vector 32 Ty.u8)
          (.builtin s (.vector 32 Ty.u8) .splat [.intLit s Ty.u8 0x22])))) =
      .ev (.ok v1 stP) := by
    have h := runTask_expr_eqSplat p o s v 0x22 stP (K + 56) h0 (by decide)
    simpa [v1, qlanes, arg] using h
  have hinit2 : runTask p o (K + 60) (.expr st1
      (.binop s (.vector 32 .bool) .eq
        (.local s 0 (.vector 32 Ty.u8))
        (.cast s .ascribe (.vector 32 Ty.u8)
          (.builtin s (.vector 32 Ty.u8) .splat [.intLit s Ty.u8 0x5C])))) =
      .ev (.ok v2 st1) := by
    have h := runTask_expr_eqSplat p o s v 0x5C st1 (K + 55) h01 (by decide)
    simpa [v2, blanes, arg] using h
  have hinit3 : runTask p o (K + 59) (.expr st2
      (.binop s (.vector 32 .bool) .lt
        (.local s 0 (.vector 32 Ty.u8))
        (.cast s .ascribe (.vector 32 Ty.u8)
          (.builtin s (.vector 32 Ty.u8) .splat [.intLit s Ty.u8 0x20])))) =
      .ev (.ok v3 st2) := by
    have h := runTask_expr_ltSplat p o s v 0x20 st2 (K + 54) h02 (by decide)
    simpa [v3, clanes, arg] using h
  have hloc1 : runTask p o (K + 55) (.expr st3 (.local s 1 (.vector 32 .bool))) =
      .ev (.ok v1 st3) := by
    have h := runTask_expr_local p o (K + 54) st3 s 1 (.vector 32 .bool)
      ⟨1, v1, .const⟩ hb1
    simpa using h
  have hloc2 : runTask p o (K + 55) (.expr st3 (.local s 2 (.vector 32 .bool))) =
      .ev (.ok v2 st3) := by
    have h := runTask_expr_local p o (K + 54) st3 s 2 (.vector 32 .bool)
      ⟨2, v2, .const⟩ hb2
    simpa using h
  have hloc3 : runTask p o (K + 56) (.expr st3 (.local s 3 (.vector 32 .bool))) =
      .ev (.ok v3 st3) := by
    have h := runTask_expr_local p o (K + 55) st3 s 3 (.vector 32 .bool)
      ⟨3, v3, .const⟩ hb3
    simpa using h
  have hlen12 : qlanes.length = blanes.length := by
    simp [qlanes, blanes, maskBoolLanes]
  have hmap12 : vectorLaneMap2 (vectorBitLane .bitOr) qlanes blanes =
      some (maskBoolLanes fun i => decide ((v i).toNat = 0x22) ||
        decide ((v i).toNat = 0x5C)) := by
    unfold qlanes blanes maskBoolLanes
    exact vectorLaneMap2_bitOr_bool 32
      (fun i => decide ((v i).toNat = 0x22))
      (fun i => decide ((v i).toNat = 0x5C))
  have hor12 : evalBin .bitOr v1 v2 = .ok v12 := by
    have he : (Ty.bool == Ty.bool) = true := ty_beq_self Ty.bool
    have h := evalBin_vector_bitwise .bitOr (Or.inr (Or.inl rfl)) .bool qlanes blanes
      (maskBoolLanes fun i => decide ((v i).toNat = 0x22) ||
        decide ((v i).toNat = 0x5C)) hlen12 hmap12
    simpa [v1, v2, v12] using h
  have hinner : runTask p o (K + 56) (.expr st3
      (.binop s (.vector 32 .bool) .bitOr
        (.local s 1 (.vector 32 .bool))
        (.local s 2 (.vector 32 .bool)))) =
      .ev (.ok v12 st3) := by
    have h := runTask_expr_binop p o (K + 55) st3 s (.vector 32 .bool) .bitOr
      (.local s 1 (.vector 32 .bool))
      (.local s 2 (.vector 32 .bool))
      v1 v2 v12 hloc1 hloc2 hor12
    simpa using h
  have hlen123 : (maskBoolLanes fun i => decide ((v i).toNat = 0x22) ||
      decide ((v i).toNat = 0x5C)).length = clanes.length := by
    simp [clanes, maskBoolLanes]
  have hmap123 : vectorLaneMap2 (vectorBitLane .bitOr)
      (maskBoolLanes fun i => decide ((v i).toNat = 0x22) ||
        decide ((v i).toNat = 0x5C)) clanes =
      some (maskBoolLanes (maskPred v)) := by
    unfold clanes maskBoolLanes maskPred
    exact vectorLaneMap2_bitOr_bool 32
      (fun i => decide ((v i).toNat = 0x22) || decide ((v i).toNat = 0x5C))
      (fun i => decide ((v i).toNat < 0x20))
  have hor123 : evalBin .bitOr v12 v3 = .ok v123 := by
    have he : (Ty.bool == Ty.bool) = true := ty_beq_self Ty.bool
    have h := evalBin_vector_bitwise .bitOr (Or.inr (Or.inl rfl)) .bool
      (maskBoolLanes fun i => decide ((v i).toNat = 0x22) ||
        decide ((v i).toNat = 0x5C)) clanes
      (maskBoolLanes (maskPred v)) hlen123 hmap123
    simpa [v12, v3, v123] using h
  have houter : runTask p o (K + 57) (.expr st3
      (.binop s (.vector 32 .bool) .bitOr
        (.binop s (.vector 32 .bool) .bitOr
          (.local s 1 (.vector 32 .bool))
          (.local s 2 (.vector 32 .bool)))
        (.local s 3 (.vector 32 .bool)))) =
      .ev (.ok v123 st3) := by
    have h := runTask_expr_binop p o (K + 56) st3 s (.vector 32 .bool) .bitOr
      (.binop s (.vector 32 .bool) .bitOr
        (.local s 1 (.vector 32 .bool))
        (.local s 2 (.vector 32 .bool)))
      (.local s 3 (.vector 32 .bool))
      v12 v3 v123 hinner hloc3 hor123
    simpa using h
  have hbits := vectorBoolNat_maskEqLanes v
  have hlenMask : (maskBoolLanes (maskPred v)).length = 32 := by
    simp [maskBoolLanes]
  have hcastval : evalCast .bitCast Ty.u32 v123 = .ok result := by
    have h := evalCast_bitCast_vector_bool 32 (maskBoolLanes (maskPred v))
      (specialMaskModel v) hlenMask hbits
    simpa [v123, result] using h
  have hretExpr : runTask p o (K + 58) (.expr st3
      (.cast s .bitCast Ty.u32
        (.binop s (.vector 32 .bool) .bitOr
          (.binop s (.vector 32 .bool) .bitOr
            (.local s 1 (.vector 32 .bool))
            (.local s 2 (.vector 32 .bool)))
          (.local s 3 (.vector 32 .bool))))) =
      .ev (.ok result st3) := by
    rw [show K + 58 = (K + 57) + 1 by omega, runTask.eq_def]
    simp [evalThen, TaskRes.asEval, houter, hcastval]
  have hret : runTask p o (K + 59) (.stmt st3
      (.ret s
        (.cast s .bitCast Ty.u32
          (.binop s (.vector 32 .bool) .bitOr
            (.binop s (.vector 32 .bool) .bitOr
              (.local s 1 (.vector 32 .bool))
              (.local s 2 (.vector 32 .bool)))
            (.local s 3 (.vector 32 .bool)))))) =
      .ex (.returned result st3) :=
    runTask_stmt_ret p o (K + 58) st3 s
      (.cast s .bitCast Ty.u32
        (.binop s (.vector 32 .bool) .bitOr
          (.binop s (.vector 32 .bool) .bitOr
            (.local s 1 (.vector 32 .bool))
            (.local s 2 (.vector 32 .bool)))
          (.local s 3 (.vector 32 .bool))))
      result st3 hretExpr
  let init1 : Expr :=
    .binop s (.vector 32 .bool) .eq
      (.local s 0 (.vector 32 Ty.u8))
      (.cast s .ascribe (.vector 32 Ty.u8)
        (.builtin s (.vector 32 Ty.u8) .splat [.intLit s Ty.u8 0x22]))
  let init2 : Expr :=
    .binop s (.vector 32 .bool) .eq
      (.local s 0 (.vector 32 Ty.u8))
      (.cast s .ascribe (.vector 32 Ty.u8)
        (.builtin s (.vector 32 Ty.u8) .splat [.intLit s Ty.u8 0x5C]))
  let init3 : Expr :=
    .binop s (.vector 32 .bool) .lt
      (.local s 0 (.vector 32 Ty.u8))
      (.cast s .ascribe (.vector 32 Ty.u8)
        (.builtin s (.vector 32 Ty.u8) .splat [.intLit s Ty.u8 0x20]))
  let retE : Expr :=
    .cast s .bitCast Ty.u32
      (.binop s (.vector 32 .bool) .bitOr
        (.binop s (.vector 32 .bool) .bitOr
          (.local s 1 (.vector 32 .bool))
          (.local s 2 (.vector 32 .bool)))
        (.local s 3 (.vector 32 .bool)))
  let body3 : Stmt := .ret s retE
  let body2 : Stmt := .decl s .const 3 (.vector 32 .bool) init3 body3
  let body1 : Stmt := .decl s .const 2 (.vector 32 .bool) init2 body2
  let body0 : Stmt := .decl s .const 1 (.vector 32 .bool) init1 body1
  have hfbody : f.body = body0 := by
    rw [hbody]
    rfl
  have hdecl3 : runTask p o (K + 60) (.stmt st2
      (.decl s .const 3 (.vector 32 .bool) init3 body3)) =
      .ex (.returned result st3) := by
    have h := runTask_stmt_decl p o (K + 59) st2 s .const 3 (.vector 32 .bool)
      init3 body3 v3 st2 hinit3
    rw [h]
    simpa [st3, body3] using hret
  have hdecl2 : runTask p o (K + 61) (.stmt st1
      (.decl s .const 2 (.vector 32 .bool) init2 body2)) =
      .ex (.returned result st3) := by
    have h := runTask_stmt_decl p o (K + 60) st1 s .const 2 (.vector 32 .bool)
      init2 body2 v2 st1 hinit2
    rw [h]
    simpa [st2, body2] using hdecl3
  have hdecl1 : runTask p o (K + 62) (.stmt stP
      (.decl s .const 1 (.vector 32 .bool) init1 body1)) =
      .ex (.returned result st3) := by
    have h := runTask_stmt_decl p o (K + 61) stP s .const 1 (.vector 32 .bool)
      init1 body1 v1 stP hinit1
    rw [h]
    simpa [st1, body1] using hdecl2
  have hdefers : st3.defers = [] := by
    simp [st3, st2, st1, stP]
  have hblock : runTask p o (K + 63)
      (.stmt stP (.block f.span f.body)) = .ex (.returned result st3) := by
    have hb : runTask p o (K + 62) (.stmt { stP with defers := [] } f.body) =
        .ex (.returned result st3) := by
      have hd : ({ stP with defers := [] } : State) = stP := by
        simp [stP]
      rw [hd, hfbody]
      exact hdecl1
    have h := runTask_stmt_block_returned p o (K + 61) stP f.span f.body
      result st3 hb hdefers
    rw [show K + 63 = (K + 61) + 2 by omega]
    exact h
  have hlen : ([arg] : List Val).length = f.params.length := by
    rw [hparams]
    simp [arg, specialMaskFunc]
  have hcallBody : runTask p o (K + 63)
      (.stmt { st with env := Env.ofParams f.params [arg], defers := [] }
        (Stmt.block f.span f.body)) = .ex (.returned result st3) := by
    simpa [stP] using hblock
  have hretTy : result.hasTy f.ret = true := by
    rw [hfret]
    have hlt := specialMaskModel_lt v
    simp [result, specialMaskFunc, Val.hasTy, Val.ty?, hlt, ty_beq_self]
  let finalState : State :=
    { st3 with env := st.env, defers := st.defers }
  have hcall : runTask p o (K + 64) (.call fid [arg] st) =
      .run (.ok result finalState) := by
    have h := runTask_call_returned p o (K + 63) fid [arg] st f result st3
      hfunc hlen hcallBody hretTy
    rw [show K + 64 = (K + 63) + 1 by omega]
    simpa using h
  have hfinal : finalState = st := by
    cases st with
    | mk env heap defers nextAlloc =>
        simp [finalState, st3, st2, st1, stP]
  have hres : runTask p o (K + 64) (.call fid [arg] st) =
      .run (.ok result st) := by
    rw [hcall, hfinal]
  simpa [arg, result] using hres

theorem specialMaskFunc_call_denotation
    (p : Program) (o : ExternOracle) (fid : Nat) (f : Func)
    (hfunc : p.func? fid = some f)
    (hparams : f.params = specialMaskFunc.params)
    (hfret : f.ret = specialMaskFunc.ret)
    (hbody : f.body = specialMaskFunc.body)
    (v : Nat → UInt8) (st : State) (F : Nat) (hF : 64 ≤ F) :
    runTask p o F (.call fid [specialMaskArg v] st) =
      .run (.ok (.scalar (.int false 32 (specialMaskModel v))) st) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 64 := ⟨F - 64, by omega⟩
  exact specialMaskFunc_call_aux p o fid f hfunc hparams hfret hbody v st K

theorem specialMask_program_denotation (v : Nat → UInt8) :
    ∃ out st,
      runRaw specialMaskProgram ExternOracle.never 64 [specialMaskArg v] =
        .ok out st ∧
      out = .scalar (.int false 32 (specialMaskModel v)) ∧
      st = initialState := by
  have hfunc : specialMaskProgram.func? 0 = some specialMaskFunc := by
    simp [specialMaskProgram, Program.func?, specialMaskFunc]
  have hcall := specialMaskFunc_call_denotation specialMaskProgram
    ExternOracle.never 0 specialMaskFunc hfunc rfl rfl rfl v initialState 64
    (by decide)
  have hraw : runRaw specialMaskProgram ExternOracle.never 64
      [specialMaskArg v] =
      .ok (.scalar (.int false 32 (specialMaskModel v))) initialState := by
    have h := congrArg TaskRes.asRun hcall
    simpa [runRaw, call, specialMaskProgram, TaskRes.asRun] using h
  exact ⟨.scalar (.int false 32 (specialMaskModel v)), initialState, hraw, rfl, rfl⟩

/-! ## Non-vacuity witnesses -/

theorem witness_specialMask_clean :
    specialMaskModel (fun _ => 0x61) = 0 := by
  decide

theorem witness_specialMask_allControl :
    specialMaskModel (fun _ => 0x00) = 0xFFFFFFFF := by
  decide

theorem witness_specialMask_quote0 :
    specialMaskModel (fun i => if i = 0 then 0x22 else 0x61) = 1 := by
  decide

theorem witness_specialMask_backslash31 :
    specialMaskModel (fun i => if i = 31 then 0x5C else 0x61) = 0x80000000 := by
  decide

theorem witness_specialMask_mixed :
    specialMaskModel
      (fun i =>
        if i = 0 then 0x22
        else if i = 5 then 0x5C
        else if i = 31 then 0x1F
        else 0x61)
      = 0x80000021 := by
  decide

theorem witness_specialMask_clean_run :
    ∃ out st,
      runRaw specialMaskProgram ExternOracle.never 64
          [specialMaskArg (fun _ => 0x61)] = .ok out st ∧
      out = .scalar (.int false 32 0) := by
  obtain ⟨out, st, hrun, hout, hst⟩ :=
    specialMask_program_denotation (fun _ => 0x61)
  refine ⟨out, st, hrun, ?_⟩
  rw [hout, witness_specialMask_clean]

theorem witness_ty_vector_zero_lanes_wf_false :
    (Ty.vector 0 Ty.u8).wf = false := by
  decide

theorem witness_castOK_bitCast_vector32bool_u32 :
    castOK .bitCast (.vector 32 .bool) Ty.u32 = true := by
  decide

theorem witness_castOK_bitCast_vector32u8_u32_false :
    castOK .bitCast (.vector 32 Ty.u8) Ty.u32 = false := by
  decide

end Zjson.Theory.ZigSubset.SourceClosure
