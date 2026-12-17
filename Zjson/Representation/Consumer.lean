import Zjson.Representation.List
import Zjson.Representation.Reverse

namespace Zjson.Representation.Consumer

open Zjson.Core (AllocId)
open Zjson.Memory
open Zjson.Semantics.Model (Heap Alloc)
open Zjson.Lowering.Rel (Placement Placed)
open Zjson.Lowering.Load (targetAddress)
open LeanLLVM (Claim Mem readByte readBytes bytesToNat natToBytes Value Outcome)
open Zjson.Surface.Record

/-! ## Source bytes and the payload decode -/

def sourceBytes (m : SourceMem) : AllocId → Nat → Nat → Option (List UInt8)
  | _, _, 0 => some []
  | id, off, n + 1 =>
      match m.byte ⟨id, off⟩ with
      | none => none
      | some b =>
          match sourceBytes m id (off + 1) n with
          | none => none
          | some bs => some (b :: bs)

theorem bytesToNat_natToBytes_four (v : Nat) (h : v < 2 ^ 32) :
    bytesToNat (natToBytes v 4) = v := by
  rw [LeanLLVM.natToBytes_toNat]
  exact Nat.mod_eq_of_lt (by
    have h256 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
    rw [h256]
    exact h)

theorem bytesToNat_u32Bytes (x : UInt32) :
    bytesToNat (u32Bytes x) = x.toNat := by
  show bytesToNat (natToBytes x.toNat payloadSize) = x.toNat
  rw [LeanLLVM.natToBytes_toNat]
  show x.toNat % 256 ^ 4 = x.toNat
  exact Nat.mod_eq_of_lt (by
    have h256 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
    rw [h256]
    have hsize : UInt32.size = 2 ^ 32 := rfl
    simpa [hsize] using x.toNat_lt_size)

/-! ## Payload and successor read vocabulary -/

def payloadAddr (p : Placement) (n : Loc) : Nat :=
  p.base n.alloc + (n.off + payloadOffset)

def targetPayloadRead (p : Placement) (n : Loc) (mem : Mem) : Option Nat :=
  (readBytes mem (payloadAddr p n) payloadSize).map bytesToNat

def payloadRead (m : SourceMem) (n : Loc) : Option Nat :=
  (sourceBytes m n.alloc (n.off + payloadOffset) payloadSize).map bytesToNat

def successorRead (m : SourceMem) (n : Loc) : Option (Option Loc) :=
  m.ptr ⟨n.alloc, n.off + nextOffset⟩

def payloadValues (xs : List UInt32) : List Nat :=
  xs.map (fun x => x.toNat)

theorem payloadValues_nil : payloadValues [] = [] := rfl

theorem payloadValues_cons (x : UInt32) (xs : List UInt32) :
    payloadValues (x :: xs) = x.toNat :: payloadValues xs := rfl

theorem payloadValues_injective {xs ys : List UInt32}
    (h : payloadValues xs = payloadValues ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [payloadValues] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [payloadValues] at h
    | cons y ys =>
      simp only [payloadValues, List.map_cons, List.cons.injEq] at h
      obtain ⟨hxy, htail⟩ := h
      have hx : x = y := UInt32.toNat_inj.mp hxy
      subst hx
      exact congrArg (List.cons x) (ih htail)

theorem sourceBytes_sourceMemOfMem {codec : PointerCodec} {p : Placement} {mem : Mem}
    (id : AllocId) (off n : Nat) :
    sourceBytes (sourceMemOfMem codec p mem) id off n =
      readBytes mem (p.base id + off) n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    have hbyte : (sourceMemOfMem codec p mem).byte ⟨id, off⟩ =
        readByte mem (p.base id + off) := rfl
    simp only [sourceBytes, hbyte, readBytes, ih (off + 1), Nat.add_assoc]
    rfl

theorem sourceBytes_scalarField {id : AllocId} {off : Nat} {bs : List UInt8}
    {m : SourceMem} (h : (Assertion.scalarField id off bs).holds m) :
    sourceBytes m id off bs.length = some bs := by
  induction bs generalizing off with
  | nil => rfl
  | cons b bs ih =>
    have h0 : m.byte ⟨id, off⟩ = some b := by
      have hh := h 0 (by simp)
      simpa using hh
    have htail : ∀ k (hk : k < bs.length),
        m.byte ⟨id, off + 1 + k⟩ = some (bs[k]'hk) := by
      intro k hk
      have hh := h (k + 1) (by simp only [List.length_cons]; omega)
      simpa [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    simp only [sourceBytes, h0, List.length_cons]
    rw [ih (off := off + 1) htail]

theorem payloadRead_sourceMemOfMem (codec : PointerCodec) (p : Placement)
    (mem : Mem) (n : Loc) :
    payloadRead (sourceMemOfMem codec p mem) n = targetPayloadRead p n mem := by
  simp only [payloadRead, targetPayloadRead, payloadAddr, sourceBytes_sourceMemOfMem]

/-! ## The read view and its rules -/

def ReadChain : Option Loc → List UInt32 → List Loc → SourceMem → Prop
  | none, [], [] => fun _ => True
  | some head, x :: xs, n :: ns => fun m =>
      head = n ∧
      payloadRead m n = some x.toNat ∧
      ∃ q : Option Loc,
        successorRead m n = some q ∧
        ReadChain q xs ns m
  | _, _, _ => fun _ => False
termination_by _ _ ns => ns.length

def ReadView (head : Option Loc) (xs : List UInt32) (ns : List Loc) : Assertion where
  fp := listFootprint ns
  holds := ReadChain head xs ns

theorem ReadView_nil : ReadView none [] [] = Assertion.pure True := by
  simp [ReadView, ReadChain, Assertion.pure]
  rfl

theorem ReadView_nil_holds (m : SourceMem) :
    (ReadView none [] []).holds m ↔ True := by
  simp [ReadView, ReadChain]

theorem ReadView_fp (head : Option Loc) (xs : List UInt32) (ns : List Loc) :
    (ReadView head xs ns).fp = listFootprint ns := rfl

theorem ReadView_cons_unfold {head : Loc} {x : UInt32} {xs : List UInt32}
    {n : Loc} {ns : List Loc} {m : SourceMem} :
    (ReadView (some head) (x :: xs) (n :: ns)).holds m ↔
      head = n ∧ payloadRead m n = some x.toNat ∧
        ∃ q : Option Loc,
          successorRead m n = some q ∧
          ReadChain q xs ns m := by
  simp [ReadView, ReadChain]

theorem ReadView_cons_fold {head : Loc} {x : UInt32} {xs : List UInt32}
    {n : Loc} {ns : List Loc} {m : SourceMem} {q : Option Loc}
    (hid : head = n) (hpay : payloadRead m n = some x.toNat)
    (hsucc : successorRead m n = some q)
    (htail : ReadChain q xs ns m) :
    (ReadView (some head) (x :: xs) (n :: ns)).holds m :=
  ReadView_cons_unfold.mpr ⟨hid, hpay, q, hsucc, htail⟩

theorem readView_of_listRep {head : Option Loc} {xs : List UInt32}
    {ns : List Loc} {m : SourceMem}
    (h : (ListRep head xs ns).holds m) :
    (ReadView head xs ns).holds m := by
  induction ns generalizing head xs with
  | nil =>
    cases head with
    | none =>
      cases xs with
      | nil => exact (ReadView_nil_holds m).mpr trivial
      | cons x xs =>
        simp only [ListRep, listHolds] at h
    | some hd =>
      cases xs <;>
        simp only [ListRep, listHolds] at h
  | cons n ns ih =>
    cases head with
    | none =>
      cases xs <;>
        simp only [ListRep, listHolds] at h
    | some hd =>
      cases xs with
      | nil =>
        simp only [ListRep, listHolds] at h
      | cons x xs =>
        obtain ⟨hid, q, hstar⟩ := ListRep_cons_unfold.mp h
        obtain ⟨hnf, htail, -⟩ := hstar
        obtain ⟨hscalar, hptr, -⟩ := (nodeFields_holds_iff n x q m).mp hnf
        have hpay : payloadRead m n = some x.toNat := by
          show (sourceBytes m n.alloc (n.off + payloadOffset) payloadSize).map bytesToNat =
            some x.toNat
          rw [show payloadSize = (u32Bytes x).length from (u32Bytes_length x).symm]
          rw [sourceBytes_scalarField hscalar]
          simp [bytesToNat_u32Bytes]
        exact ReadView_cons_fold (q := q) hid hpay hptr (ih htail)

/-! ## Payload traversal, sum, and fold -/

def readPayloads (m : SourceMem) : List Loc → Option (List Nat)
  | [] => some []
  | n :: ns =>
      match payloadRead m n with
      | none => none
      | some v =>
          match readPayloads m ns with
          | some vs => some (v :: vs)
          | none => none

theorem readPayloads_nil (m : SourceMem) : readPayloads m [] = some [] := rfl

theorem readPayloads_cons_of_payload {m : SourceMem} {n : Loc} {ns : List Loc}
    {v : Nat} (h : payloadRead m n = some v) :
    readPayloads m (n :: ns) =
      (readPayloads m ns).map (fun vs => v :: vs) := by
  show (match payloadRead m n with
        | none => none
        | some v => match readPayloads m ns with
          | some vs => some (v :: vs)
          | none => none) =
      (readPayloads m ns).map (fun vs => v :: vs)
  rw [h]
  cases readPayloads m ns <;> rfl

theorem readPayloads_of_readChain {head : Option Loc} {xs : List UInt32}
    {ns : List Loc} {m : SourceMem}
    (h : ReadChain head xs ns m) :
    readPayloads m ns = some (payloadValues xs) := by
  induction ns generalizing head xs with
  | nil =>
    cases head with
    | none =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp only [ReadChain] at h
    | some hd =>
      cases xs <;>
        simp only [ReadChain] at h
  | cons n ns ih =>
    cases head with
    | none =>
      cases xs <;>
        simp only [ReadChain] at h
    | some hd =>
      cases xs with
      | nil =>
        simp only [ReadChain] at h
      | cons x xs =>
        have h' : (ReadView (some hd) (x :: xs) (n :: ns)).holds m := h
        rw [ReadView_cons_unfold] at h'
        obtain ⟨-, hp, q, -, htail⟩ := h'
        rw [readPayloads_cons_of_payload hp, ih htail]
        simp [payloadValues]

theorem readPayloads_listRep {head : Option Loc} {xs : List UInt32}
    {ns : List Loc} {m : SourceMem}
    (h : (ListRep head xs ns).holds m) :
    readPayloads m ns = some (payloadValues xs) :=
  readPayloads_of_readChain (readView_of_listRep h)

def readSum (m : SourceMem) (ns : List Loc) : Nat :=
  match readPayloads m ns with
  | some vs => vs.sum
  | none => 0

theorem readSum_listRep {head : Option Loc} {xs : List UInt32}
    {ns : List Loc} {m : SourceMem}
    (h : (ListRep head xs ns).holds m) :
    readSum m ns = (payloadValues xs).sum := by
  simp [readSum, readPayloads_listRep h]

def foldMod (modulus mul : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => (v + mul * foldMod modulus mul vs) % modulus

theorem foldMod_cons (modulus mul : Nat) (v : Nat) (vs : List Nat) :
    foldMod modulus mul (v :: vs) =
      (v + mul * foldMod modulus mul vs) % modulus := rfl

theorem foldMod_order_regression :
    foldMod (2 ^ 32) 31 ([7, 9] : List Nat) = 286 ∧
      foldMod (2 ^ 32) 31 ([9, 7] : List Nat) = 226 ∧
      foldMod (2 ^ 32) 31 ([7, 9] : List Nat) ≠
        foldMod (2 ^ 32) 31 ([9, 7] : List Nat) := by
  decide

def readFold (modulus mul : Nat) (m : SourceMem) (ns : List Loc) : Nat :=
  match readPayloads m ns with
  | some vs => foldMod modulus mul vs
  | none => 0

theorem readFold_listRep {modulus mul : Nat} {head : Option Loc}
    {xs : List UInt32} {ns : List Loc} {m : SourceMem}
    (h : (ListRep head xs ns).holds m) :
    readFold modulus mul m ns = foldMod modulus mul (payloadValues xs) := by
  simp [readFold, readPayloads_listRep h]

/-! ## The target read claim -/

def ReadClaim (codec : PointerCodec) (p : Placement) :
    Option Loc → List UInt32 → List Loc → Mem → Prop
  | none, [], [] => fun _ => True
  | some head, x :: xs, n :: ns => fun mem =>
      head = n ∧ targetPayloadRead p n mem = some x.toNat ∧
        ∃ (bs : List UInt8) (q : Option Loc),
          readBytes mem (nextAddr p n) codec.width = some bs ∧
          codec.decode bs = some q ∧
          ReadClaim codec p q xs ns mem
  | _, _, _ => fun _ => False
termination_by _ _ ns => ns.length

def readClaim (codec : PointerCodec) (p : Placement)
    (head : Option Loc) (xs : List UInt32) (ns : List Loc) : Claim where
  holds := ReadClaim codec p head xs ns
  foot := imageFootprint p (listFootprint ns)

theorem readView_interpret_agrees (codec : PointerCodec) (p : Placement)
    (head : Option Loc) (xs : List UInt32) (ns : List Loc) :
    ClaimAgrees (interpret codec p (ReadView head xs ns))
      (readClaim codec p head xs ns) := by
  constructor
  · intro mem
    show ReadChain head xs ns (sourceMemOfMem codec p mem) ↔
      ReadClaim codec p head xs ns mem
    induction ns generalizing head xs with
    | nil =>
      cases head with
      | none =>
        cases xs with
        | nil => simp only [ReadChain, ReadClaim]
        | cons x xs => simp only [ReadChain, ReadClaim]
      | some hd =>
        cases xs <;> simp only [ReadChain, ReadClaim]
    | cons n ns ih =>
      cases head with
      | none =>
        cases xs <;> simp only [ReadChain, ReadClaim]
      | some hd =>
        cases xs with
        | nil => simp only [ReadChain, ReadClaim]
        | cons x xs =>
          have hpayload := payloadRead_sourceMemOfMem codec p mem n
          have hsucc : successorRead (sourceMemOfMem codec p mem) n =
              (readBytes mem (nextAddr p n) codec.width).bind codec.decode := by
            simp only [successorRead, sourceMemOfMem, nextAddr]
            rw [← Nat.add_assoc]
          simp only [ReadChain, ReadClaim, hpayload, hsucc]
          constructor
          · rintro ⟨rfl, hp, q, hs, htail⟩
            refine ⟨rfl, hp, ?_⟩
            cases hb : readBytes mem (nextAddr p hd) codec.width with
            | none =>
              rw [hb] at hs
              cases hs
            | some bs =>
              rw [hb] at hs
              exact ⟨bs, q, rfl, hs, (ih q xs).mp htail⟩
          · rintro ⟨rfl, hp, bs, q, hbs, hdec, htail⟩
            refine ⟨rfl, hp, q, ?_, (ih q xs).mpr htail⟩
            rw [hbs]
            exact hdec
  · intro a
    exact Iff.rfl

/-! ## Consuming the reversal post -/

theorem reversalPost_ret {codec : PointerCodec} {p : Placement} {h : Heap}
    {xs : List UInt32} {ns : List Loc} {args : List Value} {mem : Mem}
    {next : Nat} {r : Nat} {m : Mem}
    (hpost : ReversalPost codec p h xs ns args mem next
      (.ret (some (.ptr r)) m)) :
    ∃ prev : Option Loc,
      r = targetAddress p prev ∧
      (ListRep prev xs.reverse ns.reverse).holds (sourceMemOfMem codec p m) := by
  obtain ⟨prev, hr, hrep, -⟩ := hpost
  exact ⟨prev, hr, hrep⟩

theorem readPayloads_reversal_post {codec : PointerCodec} {p : Placement}
    {h : Heap} {xs : List UInt32} {ns : List Loc} {args : List Value}
    {mem : Mem} {next : Nat} {r : Nat} {m : Mem}
    (hpost : ReversalPost codec p h xs ns args mem next
      (.ret (some (.ptr r)) m)) :
    ∃ prev : Option Loc,
      r = targetAddress p prev ∧
      readPayloads (sourceMemOfMem codec p m) ns.reverse =
        some (payloadValues xs.reverse) := by
  obtain ⟨prev, hr, hrep⟩ := reversalPost_ret hpost
  exact ⟨prev, hr, readPayloads_listRep hrep⟩

theorem readSum_reversal_post {codec : PointerCodec} {p : Placement}
    {h : Heap} {xs : List UInt32} {ns : List Loc} {args : List Value}
    {mem : Mem} {next : Nat} {r : Nat} {m : Mem}
    (hpost : ReversalPost codec p h xs ns args mem next
      (.ret (some (.ptr r)) m)) :
    ∃ prev : Option Loc,
      r = targetAddress p prev ∧
      readSum (sourceMemOfMem codec p m) ns.reverse =
        (payloadValues xs.reverse).sum := by
  obtain ⟨prev, hr, hrep⟩ := reversalPost_ret hpost
  exact ⟨prev, hr, readSum_listRep hrep⟩

theorem readFold_reversal_post {modulus mul : Nat} {codec : PointerCodec}
    {p : Placement} {h : Heap} {xs : List UInt32} {ns : List Loc}
    {args : List Value} {mem : Mem} {next : Nat} {r : Nat} {m : Mem}
    (hpost : ReversalPost codec p h xs ns args mem next
      (.ret (some (.ptr r)) m)) :
    ∃ prev : Option Loc,
      r = targetAddress p prev ∧
      readFold modulus mul (sourceMemOfMem codec p m) ns.reverse =
        foldMod modulus mul (payloadValues xs.reverse) := by
  obtain ⟨prev, hr, hrep⟩ := reversalPost_ret hpost
  exact ⟨prev, hr, readFold_listRep (modulus := modulus) (mul := mul) hrep⟩

theorem readFold_reversal_post_diff {modulus mul : Nat} {codec : PointerCodec}
    {p : Placement} {h : Heap} {xs : List UInt32} {ns : List Loc}
    {args : List Value} {mem : Mem} {next : Nat} {r : Nat} {m : Mem}
    (hpost : ReversalPost codec p h xs ns args mem next
      (.ret (some (.ptr r)) m))
    (hne : foldMod modulus mul (payloadValues xs.reverse) ≠
      foldMod modulus mul (payloadValues xs)) :
    ∃ prev : Option Loc,
      r = targetAddress p prev ∧
      readFold modulus mul (sourceMemOfMem codec p m) ns.reverse ≠
        foldMod modulus mul (payloadValues xs) := by
  obtain ⟨prev, hr, hfold⟩ :=
    readFold_reversal_post (modulus := modulus) (mul := mul) hpost
  refine ⟨prev, hr, ?_⟩
  rw [hfold]
  exact hne

/-! ## Axiom report -/

#print axioms sourceBytes
#print axioms bytesToNat_natToBytes_four
#print axioms bytesToNat_u32Bytes
#print axioms payloadAddr
#print axioms targetPayloadRead
#print axioms payloadRead
#print axioms successorRead
#print axioms payloadValues
#print axioms payloadValues_nil
#print axioms payloadValues_cons
#print axioms payloadValues_injective
#print axioms sourceBytes_sourceMemOfMem
#print axioms sourceBytes_scalarField
#print axioms payloadRead_sourceMemOfMem
#print axioms ReadChain
#print axioms ReadView
#print axioms ReadView_nil
#print axioms ReadView_nil_holds
#print axioms ReadView_fp
#print axioms ReadView_cons_unfold
#print axioms ReadView_cons_fold
#print axioms readView_of_listRep
#print axioms readPayloads
#print axioms readPayloads_nil
#print axioms readPayloads_cons_of_payload
#print axioms readPayloads_of_readChain
#print axioms readPayloads_listRep
#print axioms readSum
#print axioms readSum_listRep
#print axioms foldMod
#print axioms foldMod_cons
#print axioms foldMod_order_regression
#print axioms readFold
#print axioms readFold_listRep
#print axioms ReadClaim
#print axioms readClaim
#print axioms readView_interpret_agrees
#print axioms reversalPost_ret
#print axioms readPayloads_reversal_post
#print axioms readSum_reversal_post
#print axioms readFold_reversal_post
#print axioms readFold_reversal_post_diff
