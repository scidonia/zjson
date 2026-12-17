import Zjson.Semantics.Model.StoreFacts
import Zjson.Writer.PushRecSource
import Zjson.Writer.PushRecDefs
import Zjson.Theory.Hoare.Spatial
import Zjson.Theory.Hoare.Triple
import Zjson.JsonSurface.DenoteExt.Simulation
import Zjson.JsonSurface.DenoteExt.Core
import Zjson.JsonSurface.Writer.Fixture

namespace Zjson.Writer

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.JsonSurface.DenoteExt
open Zjson.Theory.Hoare
open Zjson.JsonSurface.Writer (writerLocals writerHeap writerRecDesc writerCountDesc)

/-!
# Total correctness of the pinned `pushRec`

`pushRec_total_correct` is about the Lean model's execution of the resolved
body of the pinned source: Lean-LLVM
`89250da2e85080b0c4aaa4a8da87fc96863eea6c`, file
`kernel/json/zig/walk.zig` lines 425-428, four-line sha256
`314555796ce2a3d5cc076d91bd88e3c12be93687cbf16be6be52e8255b079055`.

Proved here: termination, normal void return, the count increment, the
initialised prefix ending in the packed record, and preservation of every byte
and initialisation bit outside the written slot and count cell, for every state
satisfying `PushRecPre`.

Assumed, not proved here: stock Zig 0.17.1 preserves the intended source
semantics for this defined body at the pinned `x86_64-linux-gnu` target and
`ReleaseFast` mode; the model's pointer, byte, and word semantics agree with
the intended Zig memory model; the parser/resolver faithfully denote the pinned
bytes (the pin and the build-time parse guard are the evidence, not this
theorem). `pushRec` calls no extern and links no helper, so no ABI or
linked-extern contract is assumed. The stronger span conditions of the abstract
JSON tape and the establishment of `PushRecPre` are caller obligations and are
not assumed by this theorem.
-/

private theorem packedWord_lt_two_pow_64 (tag start stop : Nat)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    Zjson.JsonSurface.Writer.packedWord tag start stop < 2 ^ 64 := by
  have h1 : start <<< 4 < 2 ^ 34 := by
    rw [Nat.shiftLeft_eq]
    calc start * 2 ^ 4 < 2 ^ 30 * 2 ^ 4 := Nat.mul_lt_mul_of_pos_right hs (by decide)
      _ = 2 ^ 34 := by rw [← Nat.pow_add]
  have h2 : stop <<< 34 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc stop * 2 ^ 34 < 2 ^ 30 * 2 ^ 34 := Nat.mul_lt_mul_of_pos_right hp (by decide)
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  have htag : tag < 2 ^ 34 := Nat.lt_trans ht (Nat.pow_lt_pow_right (by decide) (by omega))
  have hmid : tag ||| (start <<< 4) < 2 ^ 34 := Nat.or_lt_two_pow htag h1
  have hmid' : tag ||| (start <<< 4) < 2 ^ 64 :=
    Nat.lt_trans hmid (Nat.pow_lt_pow_right (by decide) (by omega))
  unfold Zjson.JsonSurface.Writer.packedWord
  exact Nat.or_lt_two_pow hmid' h2

private theorem read?_storeBytes_self (h : Heap) (p : PtrDesc) (i v : Nat)
    (hp : p.elem = .u64) (hv : v < 2 ^ 64)
    (hwf : Ptr.writeFault? p h i = none) :
    Ptr.read? p (storeBytes h p i v) i = .ok v := by
  have hb : p.elem.bytes = 8 := by rw [hp]; rfl
  exact Ptr.read?_storeBytes_self h p i v hwf (by rw [hb]; simpa using hv)

/-- The fault check of a read is unchanged by a store at another element of the
same `u64` pointer. -/
private theorem readFault?_storeBytes_ne (h : Heap) (p : PtrDesc) (i j : Nat) (v : Nat)
    (hp : p.elem = .u64) (hij : j ≠ i) :
    Ptr.readFault? p (storeBytes h p i v) j = Ptr.readFault? p h j := by
  have hp8 : p.elem.bytes = 8 := by rw [hp]; rfl
  cases hl : h.lookup p.alloc with
  | none =>
      have hH : (storeBytes h p i v).lookup p.alloc = none :=
        Ptr.storeBytes_lookup_none h p i v p.alloc hl
      simp only [Ptr.readFault?, hH, hl]
  | some a =>
      rcases Ptr.storeBytes_lookup_some h p i v p.alloc a hl with ⟨a', ha', hext⟩
      simp only [Ptr.readFault?, ha', hl, hext]
      by_cases hc : decide (p.offset + j * p.elem.bytes + p.elem.bytes ≤ a.extent) = true
      · simp only [hc]
        apply Ptr.uninit?_congr
        intro t ht
        rw [hp8] at ht
        have hnot : ¬ InElem p i p.alloc (p.offset + j * p.elem.bytes + t) := by
          intro hw
          simp only [InElem] at hw
          rw [hp8] at hw
          omega
        rw [← Heap.initialized_of_lookup (storeBytes h p i v) p.alloc a' ha'
              (p.offset + j * p.elem.bytes + t),
            Ptr.storeBytes_initialized_outside h p i v hnot,
            Heap.initialized_of_lookup h p.alloc a hl (p.offset + j * p.elem.bytes + t)]
      · simp [hc]

/-- A store at one element of a `u64` pointer leaves a read at another element
unchanged. -/
private theorem read?_storeBytes_ne (h : Heap) (p : PtrDesc) (i j : Nat) (v : Nat)
    (hp : p.elem = .u64) (hij : j ≠ i) :
    Ptr.read? p (storeBytes h p i v) j = Ptr.read? p h j := by
  have hp8 : p.elem.bytes = 8 := by rw [hp]; rfl
  have hf := readFault?_storeBytes_ne h p i j v hp hij
  cases hl : h.lookup p.alloc with
  | none =>
      have hH : (storeBytes h p i v).lookup p.alloc = none :=
        Ptr.storeBytes_lookup_none h p i v p.alloc hl
      simp only [Ptr.read?, Ptr.readFault?, hl, hH]
  | some a =>
      rcases Ptr.storeBytes_lookup_some h p i v p.alloc a hl with ⟨a', ha', hext⟩
      by_cases hfj : Ptr.readFault? p h j = none
      · have hfs : Ptr.readFault? p (storeBytes h p i v) j = none := by
          rw [hf]; exact hfj
        rw [Ptr.read?_of_fault_none p (storeBytes h p i v) j a' ha' hfs,
            Ptr.read?_of_fault_none p h j a hl hfj]
        rw [hp8]
        have hbytes : Ptr.bytesNat a' (p.offset + j * 8) 8 =
            Ptr.bytesNat a (p.offset + j * 8) 8 := by
          apply Ptr.bytesNat_congr
          intro t ht
          rcases (Ptr.readFault?_eq_none_iff p h j a hl).mp hfj with ⟨hb, hr⟩
          rw [hp8] at hb
          have hlt : p.offset + j * 8 + t < a.extent := by omega
          have hlt' : p.offset + j * 8 + t < a'.extent := by rw [hext]; exact hlt
          have hb1 : h.byte? p.alloc (p.offset + j * 8 + t) =
              some (a.bytes (p.offset + j * 8 + t)) :=
            Heap.byte?_of_lookup h p.alloc a hl _ hlt
          have hb2 : (storeBytes h p i v).byte? p.alloc (p.offset + j * 8 + t) =
              some (a'.bytes (p.offset + j * 8 + t)) :=
            Heap.byte?_of_lookup (storeBytes h p i v) p.alloc a' ha' _ hlt'
          have hnot : ¬ InElem p i p.alloc (p.offset + j * 8 + t) := by
            intro hw
            simp only [InElem] at hw
            rw [hp8] at hw
            omega
          have hs : some (a'.bytes (p.offset + j * 8 + t)) =
              some (a.bytes (p.offset + j * 8 + t)) := by
            rw [← hb2, Ptr.storeBytes_byte?_outside h p i v hnot, hb1]
          exact Option.some.inj hs
        rw [hbytes]
      · cases hfj' : Ptr.readFault? p h j with
        | none => exact absurd hfj' hfj
        | some f =>
            have hfs : Ptr.readFault? p (storeBytes h p i v) j = some f := by
              rw [hf, hfj']
            simp only [Ptr.read?, hfj', hfs]

/-- The same frame in the shifted-pointer presentation the body's store uses. -/
private theorem read?_storeBytes_shift_ne (h : Heap) (p : PtrDesc) (i j : Nat) (v : Nat)
    (hp : p.elem = .u64) (hij : j ≠ i) :
    Ptr.read? p (storeBytes h { p with offset := p.offset + i * p.elem.bytes } 0 v) j =
      Ptr.read? p h j := by
  have heq : storeBytes h { p with offset := p.offset + i * p.elem.bytes } 0 v =
      storeBytes h p i v := by
    simp [storeBytes, Nat.zero_mul, Nat.add_zero]
  rw [heq]
  exact read?_storeBytes_ne h p i j v hp hij

/-- A store through element `i` of `q` leaves a read of element `j` of `p`
unchanged when the two `u64` byte ranges are disjoint. -/
private theorem read?_storeBytes_disjoint (h : Heap) (p q : PtrDesc) (i j v : Nat)
    (_hp : p.elem = .u64) (_hq : q.elem = .u64)
    (hd : ElemDisjoint q i p j) :
    Ptr.read? p (storeBytes h q i v) j = Ptr.read? p h j :=
  Ptr.read?_storeBytes_disjoint h q p i j v hd

/-- Reading element `0` of a pointer shifted by `k` elements is reading element
`k` of the pointer. -/
private theorem read?_shift (p : PtrDesc) (h : Heap) (k : Nat) :
    Ptr.read? { p with offset := p.offset + k * p.elem.bytes } h 0 = Ptr.read? p h k := by
  simp only [Ptr.read?, Ptr.readFault?, Nat.zero_mul, Nat.add_zero]

private theorem getD_append_left {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α)
    (h : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_self {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- The slot store of the writer is within the tape's extent. -/
private theorem writeFault?_shift_none (h : Heap) (p : PtrDesc) (k capacity : Nat)
    (hp : p.elem = .u64) (hw : p.isConst = false)
    (hroom : Zjson.JsonSurface.Writer.room k capacity)
    (hext : ∃ a, h.lookup p.alloc = some a ∧
      p.offset + capacity * p.elem.bytes ≤ a.extent) :
    Ptr.writeFault? { p with offset := p.offset + k * p.elem.bytes } h 0 = none := by
  have hp8 : p.elem.bytes = 8 := by rw [hp]; rfl
  rcases hext with ⟨a, ha, hext⟩
  have hk : k < capacity := hroom
  have hb : p.offset + k * 8 + 8 ≤ a.extent := by
    rw [hp8] at hext
    omega
  simp [Ptr.writeFault?, hp8, hw, ha, hb, Nat.zero_mul, Nat.add_zero]

/-- The count increment's `u64` addition does not overflow. -/
private theorem add?_one (m : Nat) (hm : m + 1 ≤ Ty.maxValue .u64) :
    add? (.scalar (.u64 (UInt64.ofNat m))) (.scalar (.u64 1)) =
      .ok (.scalar (.u64 (UInt64.ofNat (m + 1)))) := by
  have hm64 : m < 2 ^ 64 := by
    have h := hm
    simp only [Ty.maxValue] at h
    omega
  have hm' : m % 2 ^ 64 = m := Nat.mod_eq_of_lt hm64
  simp [add?, arithTy, EValue.toNat?, Value.ty, Ty.isUnsigned, EValue.ofNatAt, hm', hm]

private theorem shl?_u64_4 (a : Nat) (ha : a < 2 ^ 64) :
    shl? (.scalar (.u64 (UInt64.ofNat a))) (.scalar (.u64 4)) =
      .ok (.scalar (.u64 (UInt64.ofNat (a <<< 4)))) := by
  have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt ha
  simp [shl?, arithTy, EValue.toNat?, Value.ty, Ty.isUnsigned, ha', EValue.ofNatAt]

private theorem shl?_u64_34 (a : Nat) (ha : a < 2 ^ 64) :
    shl? (.scalar (.u64 (UInt64.ofNat a))) (.scalar (.u64 34)) =
      .ok (.scalar (.u64 (UInt64.ofNat (a <<< 34)))) := by
  have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt ha
  simp [shl?, arithTy, EValue.toNat?, Value.ty, Ty.isUnsigned, ha', EValue.ofNatAt]

private theorem bitOr?_u64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    bitOr? (.scalar (.u64 (UInt64.ofNat a))) (.scalar (.u64 (UInt64.ofNat b))) =
      .ok (.scalar (.u64 (UInt64.ofNat (a ||| b)))) := by
  have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 64 = b := Nat.mod_eq_of_lt hb
  simp [bitOr?, arithTy, EValue.toNat?, Value.ty, Ty.isUnsigned, ha', hb',
    EValue.ofNatAt]

/-- The packed-field expression of the pinned body evaluates to the packed
record word. -/
private theorem evalS_packed (env : EEnv) (h : Heap) (tag start stop : Nat)
    (htag : EEnv.lookup env 2 = some ⟨2, .scalar (.u64 (UInt64.ofNat tag)), .const⟩)
    (hstart : EEnv.lookup env 3 = some ⟨3, .scalar (.u64 (UInt64.ofNat start)), .const⟩)
    (hstop : EEnv.lookup env 4 = some ⟨4, .scalar (.u64 (UInt64.ofNat stop)), .const⟩)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    evalS env h
      (SExpr.bitOr ⟨113, 145⟩
        (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
          (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
            (SExpr.u64Lit ⟨129, 130⟩ 4)))
        (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
          (SExpr.u64Lit ⟨143, 145⟩ 34))) =
      .ok (.scalar (.u64 (UInt64.ofNat
        (Zjson.JsonSurface.Writer.packedWord tag start stop)))) := by
  have hstart34 : start <<< 4 < 2 ^ 34 := by
    rw [Nat.shiftLeft_eq]
    calc start * 2 ^ 4 < 2 ^ 30 * 2 ^ 4 := Nat.mul_lt_mul_of_pos_right hs (by decide)
      _ = 2 ^ 34 := by rw [← Nat.pow_add]
  have hstart4 : start <<< 4 < 2 ^ 64 :=
    Nat.lt_trans hstart34 (Nat.pow_lt_pow_right (by decide) (by omega))
  have hmid34 : tag ||| (start <<< 4) < 2 ^ 34 :=
    Nat.or_lt_two_pow
      (Nat.lt_trans ht (Nat.pow_lt_pow_right (by decide) (by omega))) hstart34
  have hmid : tag ||| (start <<< 4) < 2 ^ 64 :=
    Nat.lt_trans hmid34 (Nat.pow_lt_pow_right (by decide) (by omega))
  have hstop34 : stop <<< 34 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc stop * 2 ^ 34 < 2 ^ 30 * 2 ^ 34 := Nat.mul_lt_mul_of_pos_right hp (by decide)
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  have htag64 : tag < 2 ^ 64 :=
    Nat.lt_trans ht (Nat.pow_lt_pow_right (by decide) (by omega))
  have hstart64 : start < 2 ^ 64 :=
    Nat.lt_trans hs (Nat.pow_lt_pow_right (by decide) (by omega))
  have hstop64 : stop < 2 ^ 64 :=
    Nat.lt_trans hp (Nat.pow_lt_pow_right (by decide) (by omega))
  have e2 : evalS env h (SExpr.local ⟨113, 116⟩ 2 .u64) =
      .ok (.scalar (.u64 (UInt64.ofNat tag))) := by
    simp only [evalS, htag]
  have e3 : evalS env h (SExpr.local ⟨120, 125⟩ 3 .u64) =
      .ok (.scalar (.u64 (UInt64.ofNat start))) := by
    simp only [evalS, hstart]
  have e4 : evalS env h (SExpr.local ⟨135, 139⟩ 4 .u64) =
      .ok (.scalar (.u64 (UInt64.ofNat stop))) := by
    simp only [evalS, hstop]
  have e5 : evalS env h (SExpr.u64Lit ⟨129, 130⟩ 4) = .ok (.scalar (.u64 4)) := rfl
  have e6 : evalS env h (SExpr.u64Lit ⟨143, 145⟩ 34) = .ok (.scalar (.u64 34)) := rfl
  have eshl3 : evalS env h
      (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
        (SExpr.u64Lit ⟨129, 130⟩ 4)) =
      .ok (.scalar (.u64 (UInt64.ofNat (start <<< 4)))) := by
    rw [show evalS env h (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
          (SExpr.u64Lit ⟨129, 130⟩ 4)) =
        lift2 shl? (evalS env h (SExpr.local ⟨120, 125⟩ 3 .u64))
          (evalS env h (SExpr.u64Lit ⟨129, 130⟩ 4)) from rfl]
    rw [e3, e5]
    exact shl?_u64_4 start hstart64
  have ebor1 : evalS env h
      (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
        (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
          (SExpr.u64Lit ⟨129, 130⟩ 4))) =
      .ok (.scalar (.u64 (UInt64.ofNat (tag ||| (start <<< 4))))) := by
    rw [show evalS env h (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
          (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
            (SExpr.u64Lit ⟨129, 130⟩ 4))) =
        lift2 bitOr? (evalS env h (SExpr.local ⟨113, 116⟩ 2 .u64))
          (evalS env h (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
            (SExpr.u64Lit ⟨129, 130⟩ 4))) from rfl]
    rw [e2, eshl3]
    exact bitOr?_u64 tag (start <<< 4) htag64 hstart4
  have eshl4 : evalS env h
      (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
        (SExpr.u64Lit ⟨143, 145⟩ 34)) =
      .ok (.scalar (.u64 (UInt64.ofNat (stop <<< 34)))) := by
    rw [show evalS env h (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
          (SExpr.u64Lit ⟨143, 145⟩ 34)) =
        lift2 shl? (evalS env h (SExpr.local ⟨135, 139⟩ 4 .u64))
          (evalS env h (SExpr.u64Lit ⟨143, 145⟩ 34)) from rfl]
    rw [e4, e6]
    exact shl?_u64_34 stop hstop64
  rw [show evalS env h
        (SExpr.bitOr ⟨113, 145⟩
          (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
            (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
              (SExpr.u64Lit ⟨129, 130⟩ 4)))
          (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
            (SExpr.u64Lit ⟨143, 145⟩ 34))) =
      lift2 bitOr?
        (evalS env h (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
          (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
            (SExpr.u64Lit ⟨129, 130⟩ 4))))
        (evalS env h (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
          (SExpr.u64Lit ⟨143, 145⟩ 34))) from rfl]
  rw [ebor1, eshl4]
  exact bitOr?_u64 (tag ||| (start <<< 4)) (stop <<< 34) hmid hstop34

/-- The `u64ToUsize` coercion of a loaded `u64` value. -/
private theorem coerce?_u64ToUsize (v : UInt64) :
    coerce? .u64ToUsize (.scalar (.u64 v)) =
      .ok (.scalar (.usize (UInt64.ofNat v.toNat))) := by
  rfl

/-! ## The pinned body's parts, as written by the resolved body -/

private abbrev p0 : SExpr := SExpr.local ⟨88, 91⟩ 0 (.manyPtr false .u64)

private abbrev i0 : SExpr := SExpr.coerce ⟨92, 109⟩ .u64ToUsize
  (SExpr.derefPtr ⟨101, 108⟩ (SExpr.local ⟨101, 106⟩ 1 (.ptr false .u64)))

private abbrev v0 : SExpr := SExpr.bitOr ⟨113, 145⟩
  (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
    (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
      (SExpr.u64Lit ⟨129, 130⟩ 4)))
  (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
    (SExpr.u64Lit ⟨143, 145⟩ 34))

private abbrev q0 : SExpr := SExpr.local ⟨152, 157⟩ 1 (.ptr false .u64)

private abbrev w0 : SExpr := SExpr.add ⟨152, 165⟩
  (SExpr.derefPtr ⟨152, 165⟩ (SExpr.local ⟨152, 157⟩ 1 (.ptr false .u64)))
  (SExpr.u64Lit ⟨163, 164⟩ 1)

private abbrev a1 : SStmt := SStmt.ptrStore ⟨88, 147⟩ p0 i0 v0

private abbrev b1 : SStmt := SStmt.seq ⟨152, 167⟩
  (SStmt.derefStore ⟨152, 165⟩ q0 w0) (SStmt.skip ⟨82, 167⟩)

private abbrev inner : SStmt := SStmt.seq ⟨88, 167⟩ a1 b1

/-- The record slot written at index `k` is disjoint from every earlier prefix
element. -/
private theorem recK_disjoint_prefix (rec : PtrDesc) (hrec : rec.elem = .u64)
    (k j : Nat) (hj : j < k) :
    ElemDisjoint { rec with offset := rec.offset + k * rec.elem.bytes } 0 rec j := by
  right; right
  have hb : rec.elem.bytes = 8 := by rw [hrec]; rfl
  rw [hb]
  simp only [Nat.zero_mul, Nat.add_zero]
  omega

/-- The count cell is disjoint from every element of the extended prefix
`[0, k]`: the earlier elements from `PrefixDisjoint`, the appended slot from
the slot/count separation fact. -/
private theorem countStore_disjoint_prefix
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∀ j, j ≤ k → ElemDisjoint cnt 0 rec j := by
  intro j hj
  have hrec8 : rec.elem.bytes = 8 := by rw [hpre.recElem]; rfl
  have hcnt8 : cnt.elem.bytes = 8 := by rw [hpre.cntElem]; rfl
  by_cases hjk : j = k
  · subst j
    rcases hpre.slotDisjointCount with h | h | h
    · exact Or.inl (fun hc => h hc.symm)
    · exact Or.inr (Or.inr (by simpa using h))
    · exact Or.inr (Or.inl (by simpa using h))
  · have hlt : j < k := by omega
    rcases hpre.prefixDisjointCount with h | h | h
    · exact Or.inl (fun hc => h hc.symm)
    · refine Or.inr (Or.inl ?_)
      rw [hcnt8] at h
      rw [hrec8, hcnt8]
      simp only [Nat.zero_mul, Nat.add_zero]
      omega
    · refine Or.inr (Or.inr ?_)
      rw [hrec8] at h
      rw [hrec8]
      simp only [Nat.zero_mul, Nat.add_zero]
      omega

/-- Every state satisfying the writer's precondition runs the pinned body to a
normal void completion with the writer's effects. -/
theorem pushRec_correct
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ (n : Nat) (h' : Heap),
      SSteps n (SConfig.initial env h pushRecBody) ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws := by
  let pw : Nat := Zjson.JsonSurface.Writer.packedWord tag start stop
  let recK : PtrDesc := { rec with offset := rec.offset + k * rec.elem.bytes }
  let h₁ : Heap := storeBytes h recK 0 pw
  let h₂ : Heap := storeBytes h₁ cnt 0 (k + 1)
  have hpw_lt : pw < 2 ^ 64 :=
    packedWord_lt_two_pow_64 tag start stop hpre.tagFits hpre.startFits hpre.stopFits
  have hinc : k + 1 < 2 ^ 64 := by
    have h := hpre.incrementDefined
    simp only [Ty.maxValue] at h
    omega
  have hslot_wf : Ptr.writeFault? recK h 0 = none :=
    writeFault?_shift_none h rec k capacity hpre.recElem hpre.recWritable
      hpre.roomBound hpre.tapeExtent
  have hwf₁ : Ptr.writeFault? cnt h₁ 0 = none := by
    rw [Ptr.writeFault?_storeBytes h cnt recK 0 0 pw]
    exact hpre.countWritable
  have hcnt_read : Ptr.read? cnt h₁ 0 = .ok k := by
    have hbridge : storeBytes h recK 0 pw = storeBytes h rec k pw := by
      show Ptr.storeLoop h rec.alloc
          (rec.offset + k * rec.elem.bytes + 0 * rec.elem.bytes) pw rec.elem.bytes 0 =
        Ptr.storeLoop h rec.alloc (rec.offset + k * rec.elem.bytes) pw rec.elem.bytes 0
      simp only [Nat.zero_mul, Nat.add_zero]
    rw [show h₁ = storeBytes h rec k pw from hbridge]
    rw [read?_storeBytes_disjoint h cnt rec k 0 pw hpre.cntElem hpre.recElem
      hpre.slotDisjointCount]
    exact hpre.countValue
  unfold pushRecBody
  have heval_p : evalS env h p0 = .ok (.ptr rec) := by
    simp only [evalS, hpre.recVal]
  have heval_i : evalS env h i0 =
      .ok (.scalar (.usize (UInt64.ofNat k))) := by
    simp only [evalS, lift1, loadPtr?, hpre.cntVal, hpre.countValue, hpre.cntElem,
      EValue.ofNatAt, coerce?_u64ToUsize, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hpre.castDefined] <;> rfl
  have heval_v : evalS env h v0 = .ok (.scalar (.u64 (UInt64.ofNat pw))) :=
    evalS_packed env h tag start stop hpre.tagVal hpre.startVal hpre.stopVal
      hpre.tagFits hpre.startFits hpre.stopFits
  have haddPtr : addPtr? (.ptr rec) (.scalar (.usize (UInt64.ofNat k))) =
      .ok (.ptr recK) := by
    have hk' : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt hpre.castDefined
    show (if rec.many then
        (match EValue.toNat? (.scalar (.usize (UInt64.ofNat k))) with
         | some i => Except.ok (EValue.ptr { rec with offset := rec.offset + i * rec.elem.bytes })
         | none => Except.error Zjson.Semantics.Exec.Fault.typeMismatch)
      else Except.error Zjson.Semantics.Exec.Fault.typeMismatch) =
      Except.ok (EValue.ptr recK)
    rw [if_pos hpre.recMany]
    rw [show EValue.toNat? (.scalar (.usize (UInt64.ofNat k))) =
          some (UInt64.ofNat k).toNat from rfl, hk']
  have hstore : storePtr? recK (.scalar (.u64 (UInt64.ofNat pw))) h =
      .ok (storeBytes h recK 0 pw) := by
    simp [storePtr?, EValue.toNat?, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hpw_lt, Ptr.write?, hslot_wf, storeBytes]
  have heval_q : evalS env h₁ q0 = .ok (.ptr cnt) := by
    simp only [evalS, hpre.cntVal]
  have hderef : evalS env h₁ (SExpr.derefPtr ⟨152, 165⟩ q0) =
      .ok (.scalar (.u64 (UInt64.ofNat k))) := by
    simp only [evalS, loadPtr?, hpre.cntVal, hcnt_read, hpre.cntElem,
      EValue.ofNatAt]
  have heval_w : evalS env h₁ w0 =
      .ok (.scalar (.u64 (UInt64.ofNat (k + 1)))) := by
    show evalS env h₁ (SExpr.add ⟨152, 165⟩ (SExpr.derefPtr ⟨152, 165⟩ q0)
        (SExpr.u64Lit ⟨163, 164⟩ 1)) =
      .ok (.scalar (.u64 (UInt64.ofNat (k + 1))))
    rw [show evalS env h₁ (SExpr.add ⟨152, 165⟩ (SExpr.derefPtr ⟨152, 165⟩ q0)
            (SExpr.u64Lit ⟨163, 164⟩ 1)) =
          lift2 add? (evalS env h₁ (SExpr.derefPtr ⟨152, 165⟩ q0))
            (evalS env h₁ (SExpr.u64Lit ⟨163, 164⟩ 1)) from rfl]
    rw [hderef]
    rw [show evalS env h₁ (SExpr.u64Lit ⟨163, 164⟩ 1) =
          .ok (.scalar (.u64 1)) from rfl]
    rw [show lift2 add? (.ok (.scalar (.u64 (UInt64.ofNat k))))
            (.ok (.scalar (.u64 1))) =
          add? (.scalar (.u64 (UInt64.ofNat k))) (.scalar (.u64 1)) from rfl]
    exact add?_one k hpre.incrementDefined
  have hstore2 : storePtr? cnt (.scalar (.u64 (UInt64.ofNat (k + 1)))) h₁ =
      .ok (storeBytes h₁ cnt 0 (k + 1)) := by
    simp [storePtr?, EValue.toNat?, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hinc, Ptr.write?, hwf₁, storeBytes]
  have hpost : PushRecPost h h₂ rec cnt tag start stop k ws := by
    refine ⟨?_, ?_, ?_⟩
    · exact read?_storeBytes_self h₁ cnt 0 (k + 1) hpre.cntElem hinc hwf₁
    · -- The record store extends the prefix, then one frame application over
      -- the count store preserves the extended prefix.
      have hlen : (ws ++ [pw]).length = k + 1 := by
        rw [List.length_append, List.length_singleton, hpre.prefixLen]
      have hprefixOld : TapePrefix h₁ rec ws := by
        refine tapePrefix_storeBytes_disjoint
          (h := h) (p := rec) (q := recK) (i := 0) (v := pw)
          hpre.«prefix» ?_
        intro j hj
        exact recK_disjoint_prefix rec hpre.recElem k j (by
          rw [hpre.prefixLen] at hj
          exact hj)
      have hprefix₁ : TapePrefix h₁ rec (ws ++ [pw]) := by
        intro i hi
        have hik : i < k + 1 := by rw [← hlen]; exact hi
        by_cases hlt : i < k
        · rw [hprefixOld i (by rw [hpre.prefixLen]; exact hlt)]
          rw [getD_append_left ws [pw] i 0 (by rw [hpre.prefixLen]; exact hlt)]
        · have hik' : i = k := by omega
          subst i
          have hself : Ptr.read? rec h₁ k = .ok pw := by
            have hsr := read?_storeBytes_self h recK 0 pw hpre.recElem hpw_lt hslot_wf
            have hshift : Ptr.read? recK (storeBytes h recK 0 pw) 0 =
                Ptr.read? rec (storeBytes h recK 0 pw) k :=
              read?_shift rec (storeBytes h recK 0 pw) k
            rw [hshift] at hsr
            exact hsr
          rw [hself, ← hpre.prefixLen, getD_append_self]
      exact tapePrefix_storeBytes_disjoint hprefix₁ (fun j hj =>
        countStore_disjoint_prefix env h rec cnt tag start stop k capacity ws hpre j
          (by rw [hlen] at hj; omega))
    · refine HeapFrame.mono
        (HeapFrame.trans
          (Ptr.storeBytes_frame h recK 0 pw)
          (Ptr.storeBytes_frame h₁ cnt 0 (k + 1))) ?_
      intro id off hw
      rcases hw with hw | hw
      · left
        simpa [InElem, Nat.zero_mul, Nat.add_zero] using hw
      · exact Or.inr hw
  have hA : SSpec (fun env' h₀ => env' = env ∧ h₀ = h) a1
      (fun env' h₀ => env' = env ∧ h₀ = h₁) :=
    ptrStore_spec env h heval_p heval_i heval_v haddPtr hstore
  have hB : SSpec (fun env' h₀ => env' = env ∧ h₀ = h₁)
      (SStmt.derefStore ⟨152, 165⟩ q0 w0)
      (fun env' h₀ => env' = env ∧ h₀ = h₂) :=
    derefStore_spec env h₁ heval_q heval_w hstore2
  have hS : SSpec (fun env' h₀ => env' = env ∧ h₀ = h₂)
      (SStmt.skip ⟨82, 167⟩) (fun env' h₀ => env' = env ∧ h₀ = h₂) :=
    skip_spec env h₂ ⟨82, 167⟩
  have hB1 : SSpec (fun env' h₀ => env' = env ∧ h₀ = h₁) b1
      (fun env' h₀ => env' = env ∧ h₀ = h₂) :=
    seq_spec hB (fun _ _ hq => hq) hS
  have hInner : SSpec (fun env' h₀ => env' = env ∧ h₀ = h) inner
      (fun env' h₀ => env' = env ∧ h₀ = h₂) :=
    seq_spec hA (fun _ _ hq => hq) hB1
  have hBody : SSpec (fun env' h₀ => env' = env ∧ h₀ = h) pushRecBody
      (fun env' h₀ => env' = env ∧ h₀ = h₂) := by
    simpa [pushRecBody, inner, b1] using block_spec hInner
  obtain ⟨n, env', h', hsteps, henv, hheq⟩ :=
    triple_of_spec hBody env h ⟨rfl, rfl⟩
  subst env'
  subst h'
  exact ⟨n, h₂, hsteps, hpost⟩

/-- The same run on the extended core machine, at the translated entry body. -/
theorem pushRec_correct_core
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ (n : Nat) (h' : Heap),
      ESteps n (EConfig.initial env h (toEStmt pushRecBody))
        ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws := by
  obtain ⟨n, h', hsteps, hpost⟩ :=
    pushRec_correct env h rec cnt tag start stop k capacity ws hpre
  refine ⟨n, h', ?_, hpost⟩
  have hs := ssteps_simulates hsteps
  rw [show toEConfig (SConfig.initial env h pushRecBody) =
        EConfig.initial env h (toEStmt pushRecBody) from rfl,
      show toEConfig (⟨env, h', SCtrl.done, []⟩ : SConfig) =
        (⟨env, h', ECtrl.done, []⟩ : EConfig) from rfl] at hs
  exact hs

/-- Total correctness of the function the pinned source denotes: the source
denotes `pushRecBody` as the void `pushRec` entry, and every state satisfying
the writer's precondition runs that entry body to a normal void completion with
the writer's effects. -/
theorem pushRec_total_correct
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ (d : Denotation) (n : Nat) (h' : Heap),
      denote pushRecModule = .ok d ∧
      d.surface = some pushRecBody ∧
      entryShape? d =
        some ⟨"pushRec", none,
          [(0, .manyPtr false .u64), (1, .ptr false .u64),
           (2, .u64), (3, .u64), (4, .u64)]⟩ ∧
      Option.map EFunc.body d.entry = some (toEStmt pushRecBody) ∧
      ESteps n (EConfig.initial env h (toEStmt pushRecBody))
        ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws := by
  obtain ⟨hden, hsurf, hentry, hbody⟩ := pushRec_module_denotes
  obtain ⟨n, h', hsteps, hpost⟩ :=
    pushRec_correct_core env h rec cnt tag start stop k capacity ws hpre
  exact ⟨pushRecDenotation, n, h', hden, hsurf, hentry, hbody, hsteps, hpost⟩

/-- The open-object fixture satisfies the precondition. -/
theorem pushRecPre_witness :
    PushRecPre writerLocals writerHeap writerRecDesc writerCountDesc
      2 10 11 1 4 [0] := by
  refine
    { recVal := rfl
      cntVal := rfl
      tagVal := rfl
      startVal := rfl
      stopVal := rfl
      recElem := rfl
      recMany := rfl
      recWritable := rfl
      cntElem := rfl
      cntSingle := rfl
      cntWritable := rfl
      recAligned := by decide
      cntAligned := by decide
      countValue := rfl
      countWritable := rfl
      roomBound := Zjson.JsonSurface.Writer.room_fixture
      tapeExtent := ⟨Zjson.JsonSurface.Writer.writerTape, by rfl, by decide⟩
      «prefix» := by
        intro i hi
        have hi' : i < 1 := hi
        have hi0 : i = 0 := by omega
        subst i
        rfl
      prefixLen := rfl
      slotDisjointCount := by unfold ElemDisjoint; left; decide
      prefixDisjointCount := by unfold PrefixDisjoint; left; decide
      castDefined := by decide
      incrementDefined := by decide
      tagFits := by decide
      startFits := by decide
      stopFits := by decide }

#print axioms pushRecPre_witness
#print axioms pushRec_module_denotes
#print axioms pushRec_correct
#print axioms pushRec_correct_core
#print axioms pushRec_total_correct

end Zjson.Writer
