/-
# Source tiny-builder value agreement

The shipped bounded tiny builder (`TinyRunClosure`) constructs CPython objects
through `shippedTinyConstructorOps`.  This module gives those constructed
objects a value denotation over the CPython heap (`TinyValueDenotes`, typed
through the parser's `ParserValueDenotes`), records the accepted-value grammar
of `ModelFused.tinyAccept` (`TinyAcceptGrammar`), and reduces universal
agreement over `ModelFused.tinyAccept`'s accepting domain to the per-method
value contract `TinyValueFuelValueSpec`.

The reduction is exact and sorry-free; the remaining source-level obligation is
to discharge `TinyValueFuelValueSpec` for the shipped `Tiny.string`,
`Tiny.number`, `Tiny.literal`, `Tiny.array` and `Tiny.object` bodies (including
their CPython heap content and frame preservation).  The model grammar
derivation and the source run/skip composition are proved here.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.TinyRunClosure
import Zjson.MemoryBridge.BuilderSourceWalls.TinyAcceptGrammar
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.ModelFused

/-! ## The synthetic receiver for tiny-builder objects -/

/-- A parser receiver state carrying the tiny builder's invocation heap.  The
tiny builder constructs its value graph in the invocation heap; the synthetic
receiver state only supplies the `ParserValueDenotes` interface, with no stack,
frames, pending failure, or key cache. -/
def tinyInvState (inv : Invocation) : FusedDomState :=
  { base :=
      { refs := { inv := inv, cache := [], stack := [], root := none }
        stackCap := 0
        onHeap := false
        frames := []
        pending := none
        scratch := ScratchState.empty
        keyCache := none
        cacheEnabled := false }
    stackPtr := none
    cachePtr := none
    cacheElemSize := 0 }

/-- The value denotation of a CPython object id in a tiny-builder invocation
heap: the exact parser value relation over the synthetic receiver state. -/
def TinyValueDenotes (S : Singletons) (inv : Invocation) (o : ObjId)
    (v : Value) : Prop :=
  ParserValueDenotes S Mem.empty (tinyInvState inv) (some o) v

/-- Transport a `TinyValueDenotes` fact across an invocation whose lookup keeps
every already-present cell's object image. -/
theorem TinyValueDenotes.transport {S : Singletons} {inv inv' : Invocation}
    {o : ObjId} {v : Value}
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      inv.heap.lookup x = some c →
        ∃ c' : HeapObject, inv'.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (h : TinyValueDenotes S inv o v) :
    TinyValueDenotes S inv' o v := by
  unfold TinyValueDenotes at h ⊢
  exact ParserValueDenotes.transport_heap_some
    (S := S) (m := Mem.empty) (m' := Mem.empty)
    (st := tinyInvState inv) (st' := tinyInvState inv')
    (slot := some o) (v := v)
    (by intro x c hc; exact hlook x c hc)
    (by intro h; cases h) h

/-! ## Shipped tiny-builder operation bundle -/

abbrev shippedTinyValueOps : TinyConstructorOps tinySingletons dictEnv :=
  shippedTinyConstructorOps tinySingletons dictEnv

/-- The document byte at index `k`, zero past the end. -/
def tinyByteAt (bs : Bytes) (k : Nat) : UInt8 :=
  (bs[k]?).getD 0

/-! ## Whitespace and literal-byte plumbing -/

private theorem uint8_beq_nat_beq (c : UInt8) (n : Nat) (hn : n < 256) :
    (c == UInt8.ofNat n) = (c.toNat == n) := by
  by_cases h : c = UInt8.ofNat n
  · subst c
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
    have hbeq : (UInt8.ofNat n == UInt8.ofNat n) = true :=
      beq_iff_eq.mpr rfl
    have hnat : (n == n) = true := beq_iff_eq.mpr rfl
    rw [hbeq, hnat]
  · have hcn : c.toNat ≠ n := by
      intro hh
      apply h
      apply UInt8.toNat_inj.mp
      rw [hh, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
    have hbc : (c == UInt8.ofNat n) = false := by
      cases hb : (c == UInt8.ofNat n) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) h
    have hbn : (c.toNat == n) = false := by
      cases hb : (c.toNat == n) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) hcn
    rw [hbc, hbn]

private theorem decide_uint8_eq_nat_beq (c : UInt8) (n : Nat) (hn : n < 256) :
    decide (c = UInt8.ofNat n) = (c.toNat == n) := by
  by_cases h : c = UInt8.ofNat n
  · subst c
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
    have hb : (n == n) = true := beq_iff_eq.mpr rfl
    rw [hb]
    simp
  · have hcn : c.toNat ≠ n := by
      intro hh
      apply h
      apply UInt8.toNat_inj.mp
      rw [hh, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
    have hdf : decide (c = UInt8.ofNat n) = false := by
      cases hd : decide (c = UInt8.ofNat n) with
      | false => rfl
      | true => exact absurd (of_decide_eq_true hd) h
    have hbn : (c.toNat == n) = false := by
      cases hb : (c.toNat == n) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) hcn
    rw [hdf, hbn]

theorem tinyIsWs_eq_IsSpaceB (c : UInt8) : tinyIsWs c = IsSpaceB c := by
  have hc : c.toNat < 256 := by have := c.toNat_lt; omega
  have hof : UInt8.ofNat c.toNat = c := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hc]
  have h20 : (c == 0x20) = (c.toNat == 32) := by
    have h : UInt8.ofNat 32 = 0x20 := by decide
    simpa [h] using uint8_beq_nat_beq c 32 (by decide)
  have h0A : (c == 0x0A) = (c.toNat == 10) := by
    have h : UInt8.ofNat 10 = 0x0A := by decide
    simpa [h] using uint8_beq_nat_beq c 10 (by decide)
  have h0D : (c == 0x0D) = (c.toNat == 13) := by
    have h : UInt8.ofNat 13 = 0x0D := by decide
    simpa [h] using uint8_beq_nat_beq c 13 (by decide)
  have h09 : (c == 0x09) = (c.toNat == 9) := by
    have h : UInt8.ofNat 9 = 0x09 := by decide
    simpa [h] using uint8_beq_nat_beq c 9 (by decide)
  have h20d : decide (c = (0x20 : UInt8)) = (c.toNat == 32) := by
    have h : (0x20 : UInt8) = UInt8.ofNat 32 := by decide
    simpa [h] using decide_uint8_eq_nat_beq c 32 (by decide)
  have h09d : decide (c = (0x09 : UInt8)) = (c.toNat == 9) := by
    have h : (0x09 : UInt8) = UInt8.ofNat 9 := by decide
    simpa [h] using decide_uint8_eq_nat_beq c 9 (by decide)
  have h0Ad : decide (c = (0x0A : UInt8)) = (c.toNat == 10) := by
    have h : (0x0A : UInt8) = UInt8.ofNat 10 := by decide
    simpa [h] using decide_uint8_eq_nat_beq c 10 (by decide)
  have h0Dd : decide (c = (0x0D : UInt8)) = (c.toNat == 13) := by
    have h : (0x0D : UInt8) = UInt8.ofNat 13 := by decide
    simpa [h] using decide_uint8_eq_nat_beq c 13 (by decide)
  have his : tinyIsWs c = Zjson.ParserProof.Core.isWsSpace c.toNat := by
    unfold tinyIsWs Zjson.ParserProof.Core.isWsSpace
    rw [h20, h0A, h0D, h09]
  rw [his]
  unfold Zjson.ParserProof.Core.isWsSpace IsSpaceB
  rw [h20d, h09d, h0Ad, h0Dd]
  simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

private theorem tinySpaceRun_le_length (bs : Bytes) : spaceRun bs ≤ bs.length := by
  refine ByteString.induction_on
    (C := fun bs => spaceRun bs ≤ bs.length) bs ?_ ?_
  · rw [spaceRun_empty, ByteString.length_empty]
    exact Nat.zero_le _
  · intro b rest ih
    rw [spaceRun_cons]
    split
    · rw [ByteString.length_cons]
      omega
    · exact Nat.zero_le _

private theorem tinySkipFrom_ge (bs : Bytes) (i : Nat) : i ≤ skipFrom bs i := by
  rw [skipFrom_def]
  omega

private theorem tinySkipFrom_le_length (bs : Bytes) (i : Nat)
    (h : i ≤ bs.length) : skipFrom bs i ≤ bs.length := by
  rw [skipFrom_def]
  have hs := tinySpaceRun_le_length (bs.drop i)
  have hd : (bs.drop i).length = bs.length - i := ByteString.length_drop bs i
  omega

private theorem skipFrom_step (bs : Bytes) (i : Nat) {b : UInt8}
    (hb : bs[i]? = some b) :
    skipFrom bs i = if IsSpaceB b then skipFrom bs (i + 1) else i := by
  have hdrop := ByteString.drop_eq_getElem_cons hb
  rw [skipFrom_def, hdrop]
  cases hsp : IsSpaceB b with
  | true =>
      simp only [spaceRun_cons, hsp, if_true]
      rw [skipFrom_def]
      omega
  | false =>
      simp [spaceRun_cons, hsp]

/-- The source `skipWs` scan agrees with the model's `skipFrom` when the cursor
byte function reads the document. -/
theorem tinySkipWsModel_eq_skipFrom (bytes : Nat → UInt8) (bs : Bytes)
    (hbytes : bytes = tinyByteAt bs) (n i : Nat)
    (hn : n = bs.length) (hi : i ≤ n) :
    tinySkipWsModel bytes n i = skipFrom bs i := by
  subst hn
  subst hbytes
  have hmain : ∀ d i, bs.length - i = d → i ≤ bs.length →
      tinySkipWsModel (tinyByteAt bs) bs.length i = skipFrom bs i := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
        intro i hd hi
        by_cases hlt : i < bs.length
        · have hb : bs[i]? = some bs[i] :=
            ByteString.getElem?_eq_getElem (by simpa [ByteString.length_eq_size] using hlt)
          have hbytei : tinyByteAt bs i = bs[i] := by
            unfold tinyByteAt
            rw [hb]
            rfl
          have hsp : tinyIsWs (bs[i]) = IsSpaceB (bs[i]) :=
            tinyIsWs_eq_IsSpaceB (bs[i])
          have hstep := skipFrom_step bs i hb
          have hfuel : bs.length - i + 1 =
              (bs.length - (i + 1) + 1) + 1 := by omega
          cases hspb : IsSpaceB (bs[i]) with
          | true =>
              have htiny : tinyIsWs (tinyByteAt bs i) = true := by
                rw [hbytei, hsp, hspb]
              have hrec : tinySkipWsModel (tinyByteAt bs) bs.length
                  (i + 1) = skipFrom bs (i + 1) :=
                ih (bs.length - (i + 1)) (by omega) (i + 1) rfl (by omega)
              unfold tinySkipWsModel
              rw [hfuel]
              change (if i < bs.length ∧ tinyIsWs (tinyByteAt bs i) = true then
                  tinySkipWsAux (tinyByteAt bs) bs.length
                    (bs.length - (i + 1) + 1) (i + 1) else i) = _
              rw [if_pos ⟨hlt, htiny⟩]
              have hrec' : tinySkipWsAux (tinyByteAt bs) bs.length
                  (bs.length - (i + 1) + 1) (i + 1) = skipFrom bs (i + 1) := by
                simpa [tinySkipWsModel] using hrec
              rw [hrec', hstep, if_pos hspb]
          | false =>
              have htiny : tinyIsWs (tinyByteAt bs i) = false := by
                rw [hbytei, hsp, hspb]
              unfold tinySkipWsModel
              rw [hfuel]
              change (if i < bs.length ∧ tinyIsWs (tinyByteAt bs i) = true then
                  tinySkipWsAux (tinyByteAt bs) bs.length
                    (bs.length - (i + 1) + 1) (i + 1) else i) = _
              rw [if_neg (by simp [htiny])]
              rw [hstep, if_neg (by simp [hspb])]
        · have hieq : i = bs.length := by omega
          have hmodel0 : tinySkipWsModel (tinyByteAt bs) bs.length bs.length =
              bs.length := by
            unfold tinySkipWsModel
            have hfuel0 : bs.length - bs.length + 1 = 1 := by omega
            rw [hfuel0]
            change (if bs.length < bs.length ∧
                tinyIsWs (tinyByteAt bs bs.length) = true then
                tinySkipWsAux (tinyByteAt bs) bs.length 0 (bs.length + 1)
                else bs.length) = bs.length
            simp
          rw [hieq, hmodel0]
          have hge : bs.length ≤ skipFrom bs bs.length :=
            tinySkipFrom_ge bs bs.length
          have hle : skipFrom bs bs.length ≤ bs.length :=
            tinySkipFrom_le_length bs bs.length (Nat.le_refl _)
          exact (Nat.le_antisymm hle hge).symm
  exact hmain (bs.length - i) i rfl hi

/-- The concrete document arena's byte view is the document's byte getter. -/
theorem tinyDocArena_utf8MemByte (bytes : List UInt8) (k : Nat) :
    utf8MemByte (tinyDocArena bytes).1 (tinyDocArena bytes).2 k = bytes.getD k 0 := by
  unfold tinyDocArena
  let a := Mem.empty.alloc bytes.length .borrowed
  let p := a.1
  let c : Cell :=
    { gen := p.prov.gen
      extent := bytes.length
      bytes := fun j => bytes.getD j 0
      init := fun j => decide (j < bytes.length)
      refs := 0
      borrows := 0
      owner := .borrowed }
  have hoff : p.offset = 0 := Mem.alloc_ptr_offset Mem.empty bytes.length .borrowed
  have hwid : p.width = 1 := Mem.alloc_ptr_width Mem.empty bytes.length .borrowed
  have hcell : (a.2.setCell p.prov.id c).cells p.prov.id = some c := by
    simp [Mem.setCell]
  unfold utf8MemByte
  rw [hcell]
  dsimp only
  change c.bytes (p.offset + k * p.width) = bytes.getD k 0
  have hidx : p.offset + k * p.width = k := by
    rw [hoff, hwid]
    omega
  rw [hidx]

/-- The literal byte string's length is the list's length. -/
theorem literal_length (l : List UInt8) :
    (ByteString.literal l).length = l.length := by
  rw [ByteString.length_eq_size]
  change (ByteString.literal l).data.size = l.length
  rw [show (ByteString.literal l).data = Array.mk l by rfl]
  rfl

/-! ## The per-value source contract -/

/-- The exact semantic obligation for one source `Tiny.value` body on an
accepted-value derivation: on the document byte view, with an empty active item
frame, the source recursion returns an object in the invocation heap denoting
the accepted value, advances the cursor to the model's next index, and leaves
the document view unchanged. -/
def TinyValueFuelValueSpec (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    fuel + i ≥ bs.length + 1 →
    TinyValueAt bs i v j →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o v

/-! ## Composition with the accepted model grammar -/

/-- Conditional reduction: if every source `Tiny.value` body satisfies
`TinyValueFuelValueSpec`, then the shipped source `Tiny.run` accepts every
document in `ModelFused.tinyAccept`'s accepting domain and returns an object
denoting the model value. -/
theorem shippedTiny_tinyAccept_agreement_of_valueFuel
    (hfuel : ∀ fuel : Nat, TinyValueFuelValueSpec fuel)
    (bs : List UInt8) (v : Value)
    (hacc : ModelFused.tinyAccept (ByteString.literal bs) = some v) :
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v := by
  let b : Bytes := ByteString.literal bs
  let a := tinyDocArena bs
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
  have hbnd := ModelFused.tinyAccept_bounds hacc
  have hlenB : b.length = bs.length := by
    simp [b, literal_length]
  have hbnd64 : b.length ≤ 64 := by
    have htb : ModelFused.tinyBound = 64 := rfl
    rw [hlenB]
    simpa [b, htb] using hbnd.2
  have hbnd64' : bs.length ≤ 64 := by
    rw [← hlenB]
    exact hbnd64
  obtain ⟨i, j, hskip0, hval, hskipj⟩ :=
    ModelFused.tinyAccept_accepted hacc
  have hskip0b : skipFrom b 0 = i := by simpa [b] using hskip0
  have hvalb : TinyValueAt b i v j := by simpa [b] using hval
  have hskipjL : skipFrom b j = b.length := by
    simpa [b, literal_length] using hskipj
  have hlt : i < b.length := hvalb.lt_length
  have hbytesA : ∀ k, utf8MemByte a.1 a.2 k = bs.getD k 0 :=
    fun k => tinyDocArena_utf8MemByte bs k
  have hbytesB : ∀ k, utf8MemByte a.1 a.2 k = tinyByteAt b k := by
    intro k
    rw [hbytesA k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl
    (tinyDocArena_wf bs)
    (fun k hk => tinyDocArena_readable bs k hk) hbnd64'
  dsimp only at hstart
  obtain ⟨hksInv, hdocStart, hmemStart, hitemsStart, herrStart, _⟩ := hstart
  have hKsn : ks.st.cur.n = bs.length := rfl
  have hKsi : ks.st.cur.i = 0 := rfl
  have hKsbytes : ks.st.cur.bytes = fun k => utf8MemByte a.1 a.2 k := rfl
  have hKsbytesB : ks.st.cur.bytes = tinyByteAt b := by
    rw [hKsbytes]
    funext k
    exact hbytesB k
  let ks0 := tinyKeySkipWsStep ks
  have hks0Inv : TinyKeyInvariant tinySingletons a.2 ks0 :=
    tinyKeySkipWsStep_invariant hksInv
  have hks0i : ks0.st.cur.i = i := by
    have hmodel : tinySkipWsModel ks.st.cur.bytes ks.st.cur.n 0 =
        skipFrom b 0 := by
      have h := tinySkipWsModel_eq_skipFrom ks.st.cur.bytes b hKsbytesB
        ks.st.cur.n 0 (by simpa [b, literal_length] using hKsn) (by omega)
      exact h
    change tinySkipWsModel ks.st.cur.bytes ks.st.cur.n ks.st.cur.i = i
    rw [hKsi, hmodel]
    exact hskip0b
  have hks0n : ks0.st.cur.n = b.length := by
    change ks.st.cur.n = b.length
    rw [hKsn, hlenB]
  have hks0bytes : ks0.st.cur.bytes = tinyByteAt b := by
    change ks.st.cur.bytes = tinyByteAt b
    exact hKsbytesB
  have hks0items : ks0.st.items = [] := hitemsStart
  have hks0err : ks0.st.inv.err = none := herrStart
  have hguard : ¬ ks0.st.cur.i ≥ ks0.st.cur.n := by
    rw [hks0i, hks0n]
    exact Nat.not_le.mpr hlt
  have hstep : tinyFullValueStep tinySingletons dictEnv shippedTinyValueOps ks0 =
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps
        (b.length - i + 1) ks0 := by
    unfold tinyFullValueStep
    rw [if_neg hguard]
    rw [hks0n, hks0i]
  have hfuelcond : (b.length - i + 1) + i ≥ b.length + 1 := by omega
  have hspec : TinyValueFuelValueSpec (b.length - i + 1) :=
    @hfuel (b.length - i + 1)
  dsimp only [TinyValueFuelValueSpec] at hspec
  obtain ⟨o, ksv, hrun, hcurj, hcurN, hcurB, hden⟩ :=
    hspec hks0Inv hks0items hks0err hks0n hks0bytes hks0i hfuelcond hvalb
  have hrun' : tinyFullValueStep tinySingletons dictEnv shippedTinyValueOps ks0 =
      (.ok o, ksv) := by
    rw [hstep]
    exact hrun
  let ks1 := tinyKeySkipWsStep ksv
  have hks1i : ks1.st.cur.i = b.length := by
    have hle_j : j ≤ b.length := by
      rw [← hskipjL]
      exact tinySkipFrom_ge b j
    have h := tinySkipWsModel_eq_skipFrom ksv.st.cur.bytes b hcurB
      ksv.st.cur.n ksv.st.cur.i (by rw [hcurN])
      (by rw [hcurj, hcurN]; exact hle_j)
    change tinySkipWsModel ksv.st.cur.bytes ksv.st.cur.n ksv.st.cur.i = b.length
    rw [show ksv.st.cur.i = j from hcurj]
    rw [hcurj] at h
    rw [h]
    exact hskipjL
  have hks1n : ks1.st.cur.n = b.length := by
    change ksv.st.cur.n = b.length
    exact hcurN
  have heq : ks1.st.cur.i = ks1.st.cur.n := by
    rw [hks1i, hks1n]
  have hden1 : TinyValueDenotes tinySingletons ks1.st.inv o v := by
    change TinyValueDenotes tinySingletons ksv.st.inv o v
    exact hden
  unfold tinyFullRunStep
  dsimp only
  rw [hrun']
  dsimp only
  rw [if_pos heq]
  exact ⟨o, rfl, hden1⟩

/-! ## Non-vacuity witnesses -/

/-- The accepted-value grammar is non-vacuous: `[]` is accepted by the model
tiny builder and yields a derivation. -/
theorem witness_TinyValueAt_empty :
    ∃ i j : Nat,
      TinyValueAt (ByteString.literal [0x5B, 0x5D]) i (.array []) j := by
  have h : tinyAccept (ByteString.literal [0x5B, 0x5D]) = some (.array []) := by
    decide +kernel
  obtain ⟨i, j, _, hval, _⟩ := ModelFused.tinyAccept_accepted h
  exact ⟨i, j, hval⟩

/-- `TinyValueDenotes` is non-vacuous at the static `null` singleton. -/
theorem witness_TinyValueDenotes_null :
    TinyValueDenotes tinySingletons tinyInitialInvocation tinySingletons.none .null := by
  unfold TinyValueDenotes
  refine ParserValueDenotes.nullObject (o := tinySingletons.none) rfl ?_
  unfold CellIs
  refine ⟨{ obj := .none, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [tinyInvState, tinyInitialInvocation, tinyInitialHeap, Heap.lookup,
    tinySingletons]

/-- `TinyValueDenotes` is non-vacuous at the static `true` singleton. -/
theorem witness_TinyValueDenotes_true :
    TinyValueDenotes tinySingletons tinyInitialInvocation
      tinySingletons.true (.bool true) := by
  unfold TinyValueDenotes
  refine ParserValueDenotes.bool (o := tinySingletons.true) (b := true) rfl ?_
  unfold CellIs
  refine ⟨{ obj := .bool true, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [tinyInvState, tinyInitialInvocation, tinyInitialHeap, Heap.lookup,
    tinySingletons]

/-- `TinyValueDenotes` is non-vacuous at the static `false` singleton. -/
theorem witness_TinyValueDenotes_false :
    TinyValueDenotes tinySingletons tinyInitialInvocation
      tinySingletons.false (.bool false) := by
  unfold TinyValueDenotes
  refine ParserValueDenotes.bool (o := tinySingletons.false) (b := false) rfl ?_
  unfold CellIs
  refine ⟨{ obj := .bool false, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [tinyInvState, tinyInitialInvocation, tinyInitialHeap, Heap.lookup,
    tinySingletons]

/-- The source-start state-side value denotation is non-vacuous for the null
singleton, and the model accepted grammar is non-vacuous on `[]`. -/
theorem shippedTinyValue_witnesses :
    (∃ i j : Nat,
      TinyValueAt (ByteString.literal [0x5B, 0x5D]) i (.array []) j) ∧
      TinyValueDenotes tinySingletons tinyInitialInvocation
        tinySingletons.none .null ∧
      TinyValueDenotes tinySingletons tinyInitialInvocation
        tinySingletons.true (.bool true) ∧
      TinyValueDenotes tinySingletons tinyInitialInvocation
        tinySingletons.false (.bool false) :=
  ⟨witness_TinyValueAt_empty, witness_TinyValueDenotes_null,
    witness_TinyValueDenotes_true, witness_TinyValueDenotes_false⟩

end Zjson.ParserProof.FusedRefinement
