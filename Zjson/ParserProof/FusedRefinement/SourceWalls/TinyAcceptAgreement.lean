/-
# Source tiny-builder value agreement

The shipped bounded tiny builder (`TinyRunClosure`) constructs CPython objects
through `shippedTinyConstructorOps`.  This module gives those constructed
objects a value denotation over the CPython heap (`TinyValueDenotes`, typed
through the parser's `ParserValueDenotes`), records the accepted-value grammar
of `ModelFused.tinyAccept` (`TinyAcceptGrammar`), and reduces universal
agreement over `ModelFused.tinyAccept`'s accepting domain to the per-method
value contract `TinyValueFuelValueSpec`.

The reduction is exact and sorry-free.  The literal branch
(`tinyValueFuel_literal_branch`) is discharged for the shipped `Tiny.literal`
body, including the singleton denotation; the remaining source-level
obligations are the string, number, array and object branches
(`TinyStringBranch`, `TinyNumberBranch`, `TinyArrayBranch`,
`TinyObjectBranch`), including their CPython heap content and frame
preservation.  The model grammar derivation and the source run/skip
composition are proved here.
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


/-! ## Per-method value obligations and literal discharge -/

/-- The literal branch obligation at predecessor fuel `fuel`: a model literal
at the cursor is constructed by the shipped source `Tiny.literal` body at the
model's next index, with the singleton denotation. -/
def TinyLiteralBranch (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    tinyLiteral bs i = some (v, j) →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o v

/-- The string branch obligation at predecessor fuel `fuel`. -/
def TinyStringBranch (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    bs[i]? = some 0x22 →
    tinyString bs i = some (v, j) →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o v

/-- The number branch obligation at predecessor fuel `fuel`. -/
def TinyNumberBranch (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    TinyNumberStart bs i →
    tinyNumber bs i = some (v, j) →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o v

/-- The array branch obligation at predecessor fuel `fuel`, given the child
value contract at `fuel`. -/
def TinyArrayBranch (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {vs : List Value} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    bs[i]? = some 0x5B →
    TinyArrBodyAt bs (i + 1) vs j →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.array vs)

/-- The object branch obligation at predecessor fuel `fuel`, given the child
value contract at `fuel`. -/
def TinyObjectBranch (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {ms : List (List Nat × Value)} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    bs[i]? = some 0x7B →
    TinyObjBodyAt bs (i + 1) ms j →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.object ms)

/-- The conditional reduction expressed at the level of the five shipped
`Tiny` method bodies: if the literal/string/number branches hold at every fuel
and the array/object branches hold from the child contract at the preceding
fuel, then `TinyValueFuelValueSpec` holds at every fuel. -/
theorem TinyValueFuelValueSpec_of_branches
    (hlit : ∀ fuel : Nat, TinyLiteralBranch fuel)
    (hstr : ∀ fuel : Nat, TinyStringBranch fuel)
    (hnum : ∀ fuel : Nat, TinyNumberBranch fuel)
    (harr : ∀ fuel : Nat, TinyValueFuelValueSpec fuel → TinyArrayBranch fuel)
    (hobj : ∀ fuel : Nat, TinyValueFuelValueSpec fuel → TinyObjectBranch fuel) :
    ∀ fuel : Nat, TinyValueFuelValueSpec fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro m0 ks bs i v j hinv hitems herr hn hbytes hi hfuel hval
      have hlt := hval.lt_length
      omega
  | succ fuel ih =>
      intro m0 ks bs i v j hinv hitems herr hn hbytes hi hfuel hval
      cases hval with
      | literal hlitbm =>
          exact hlit fuel hinv hitems herr hn hbytes hi hlitbm
      | string hquote hstrbm =>
          exact hstr fuel hinv hitems herr hn hbytes hi hquote hstrbm
      | number hstart hnumbm =>
          exact hnum fuel hinv hitems herr hn hbytes hi hstart hnumbm
      | array hbrack hbody =>
          exact harr fuel ih hinv hitems herr hn hbytes hi hbrack hbody
      | object hbrace hbody =>
          exact hobj fuel ih hinv hitems herr hn hbytes hi hbrace hbody

private theorem tinyConstructorEnv_dictEnv : tinyConstructorEnv dictEnv := by
  have hl : dictEnv.layout.Assumptions := by
    simpa [dictEnv] using witness_pinnedLayout
  rcases hl with ⟨_, _, hfloat, hlong, huni, hseq, hdict, _, _, _⟩
  exact ⟨hseq, hdict, huni, hlong, hfloat⟩

theorem shippedTinyValueOps_spec :
    TinyConstructorOps.Spec tinySingletons dictEnv shippedTinyValueOps :=
  shippedTinyConstructorOps_spec (S := tinySingletons) (E := dictEnv)
    tinyConstructorEnv_dictEnv

private theorem hasPrefix_getElem?_literal {bs : Bytes} {i : Nat}
    {text : List UInt8}
    (h : HasPrefix bs i (ByteString.literal text)) {k : Nat}
    (hk : k < text.length) :
    bs[i + k]? = some (text[k]'hk) := by
  unfold HasPrefix at h
  rw [literal_length] at h
  have htake : ((bs.drop i).take text.length)[k]? = (bs.drop i)[k]? := by
    rw [ByteString.getElem?_take, if_pos hk]
  have hlit : ((bs.drop i).take text.length)[k]? = some (text[k]'hk) := by
    rw [h, ByteString.getElem?_literal, List.getElem?_eq_getElem hk]
  have hdrop : (bs.drop i)[k]? = some (text[k]'hk) := by
    rw [← htake, hlit]
  rwa [ByteString.getElem?_drop] at hdrop

private theorem hasPrefix_length_le {bs : Bytes} {i : Nat} {p : Bytes}
    (h : HasPrefix bs i p) (hne : 0 < p.length) :
    i + p.length ≤ bs.length := by
  unfold HasPrefix at h
  have h1 : ((bs.drop i).take p.length).length = p.length := by
    rw [h]
  have h2 : ((bs.drop i).take p.length).length ≤ (bs.drop i).length := by
    rw [ByteString.length_take]
    exact Nat.min_le_right _ _
  have h3 : p.length ≤ (bs.drop i).length := by
    rw [← h1]
    exact h2
  rw [ByteString.length_drop] at h3
  omega

private theorem tinyMatchBytesFrom_of_hasPrefix {bs : Bytes} {i : Nat}
    {text : List UInt8} (h : HasPrefix bs i (ByteString.literal text)) :
    tinyMatchBytesFrom (tinyByteAt bs) i text = true := by
  rw [tinyMatchBytesFrom_iff]
  intro k hk
  have hget := hasPrefix_getElem?_literal h hk
  unfold tinyByteAt
  rw [hget]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem tinyLit_runEnd {bs : Bytes} {start : Nat}
    {text : List UInt8} {v0 v : Value} {next : Nat}
    (h : tinyLit bs start text v0 = some (v, next)) {c : UInt8}
    (hc : bs[start + text.length]? = some c) : isRunEnd c = true := by
  unfold tinyLit at h
  by_cases hp : literalPrefixOk bs start 0 text = true
  · rw [if_pos hp] at h
    cases ha : bs[start + text.length]? with
    | none => rw [ha] at hc; cases hc
    | some c' =>
        simp only [ha] at h
        by_cases hr : isRunEnd c' = true
        · rw [if_pos hr] at h
          rw [ha] at hc
          injection hc with hcc
          subst c'
          exact hr
        · rw [if_neg hr] at h
          simp at h
  · rw [if_neg hp] at h
    simp at h

private theorem tinyKeyInvariant_cursorPos {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) {i' : Nat}
    (hle : i' ≤ ks.st.cur.n) :
    TinyKeyInvariant S m0
      { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } } := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hinv.tiny.cursorPos (i' := i') hle
  · simpa using hinv.cache
  · intro x
    simpa using hinv.combined x

private theorem cellIs_true_of_multiSafe {S : Singletons} {s : Invocation}
    (hm : Invocation.MultiSafe S s) : CellIs s S.true (.bool true) := by
  obtain ⟨e, hl, hk, -⟩ := Heap.singletonShape_some hm.1.singleton_true
  exact ⟨e, hl, hk⟩

private theorem cellIs_false_of_multiSafe {S : Singletons} {s : Invocation}
    (hm : Invocation.MultiSafe S s) : CellIs s S.false (.bool false) := by
  obtain ⟨e, hl, hk, -⟩ := Heap.singletonShape_some hm.1.singleton_false
  exact ⟨e, hl, hk⟩

private theorem cellIs_none_of_multiSafe {S : Singletons} {s : Invocation}
    (hm : Invocation.MultiSafe S s) : CellIs s S.none .none := by
  obtain ⟨e, hl, hk, -⟩ := Heap.singletonShape_some hm.1.singleton_none
  exact ⟨e, hl, hk⟩

private theorem tinyValueFuel_literal_dispatch
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {fuel : Nat} {ks : TinyKeyClientState} {c : UInt8}
    (hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n)
    (hbyte : ks.st.cur.bytes ks.st.cur.i = c)
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E) :
    tinyValueFuel S E ops (fuel + 1) ks = tinyLiteralStepKey S E ops ks := by
  unfold tinyValueFuel
  rw [if_neg hguard]
  rw [hbyte]
  rcases hc with rfl | rfl | rfl <;> simp

private theorem tinyLiteralStepKey_true_of
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {ks : TinyKeyClientState}
    (hbyte : ks.st.cur.bytes ks.st.cur.i = 0x74)
    (hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
      [0x74, 0x72, 0x75, 0x65] = true)
    (hlen : ks.st.cur.i + 4 ≤ ks.st.cur.n)
    (hrun : ¬ (ks.st.cur.i + 4 < ks.st.cur.n ∧
      tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = false))
    {o : ObjId} {ks' : TinyKeyClientState}
    (hok : ops.newTrue
      { ks with st := { ks.st with cur := { ks.st.cur with i := ks.st.cur.i + 4 } } } =
        (.ok o, ks')) :
    tinyLiteralStepKey S E ops ks = (.ok o, ks') := by
  unfold tinyLiteralStepKey
  dsimp only
  rw [if_neg (by omega : ¬ ks.st.cur.i ≥ ks.st.cur.n)]
  have htext : tinyLiteralTextFor (ks.st.cur.bytes ks.st.cur.i) =
      [0x74, 0x72, 0x75, 0x65] := by
    rw [hbyte]
    decide
  rw [htext]
  simp only [List.length_cons, List.length_nil]
  rw [if_neg (by omega : ¬ ks.st.cur.i + 4 > ks.st.cur.n)]
  rw [if_neg (by simp [hmatch])]
  rw [if_neg hrun]
  rw [hbyte]
  rw [if_pos (by decide : (0x74 : UInt8) = 0x74)]
  rw [hok]
  rfl

private theorem tinyLiteralStepKey_false_of
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {ks : TinyKeyClientState}
    (hbyte : ks.st.cur.bytes ks.st.cur.i = 0x66)
    (hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
      [0x66, 0x61, 0x6C, 0x73, 0x65] = true)
    (hlen : ks.st.cur.i + 5 ≤ ks.st.cur.n)
    (hrun : ¬ (ks.st.cur.i + 5 < ks.st.cur.n ∧
      tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 5)) = false))
    {o : ObjId} {ks' : TinyKeyClientState}
    (hok : ops.newFalse
      { ks with st := { ks.st with cur := { ks.st.cur with i := ks.st.cur.i + 5 } } } =
        (.ok o, ks')) :
    tinyLiteralStepKey S E ops ks = (.ok o, ks') := by
  unfold tinyLiteralStepKey
  dsimp only
  rw [if_neg (by omega : ¬ ks.st.cur.i ≥ ks.st.cur.n)]
  have htext : tinyLiteralTextFor (ks.st.cur.bytes ks.st.cur.i) =
      [0x66, 0x61, 0x6C, 0x73, 0x65] := by
    rw [hbyte]
    decide
  rw [htext]
  simp only [List.length_cons, List.length_nil]
  rw [if_neg (by omega : ¬ ks.st.cur.i + 5 > ks.st.cur.n)]
  rw [if_neg (by simp [hmatch])]
  rw [if_neg hrun]
  rw [hbyte]
  rw [if_neg (by decide : ¬ (0x66 : UInt8) = 0x74)]
  rw [if_pos (by decide : (0x66 : UInt8) = 0x66)]
  rw [hok]
  rfl

private theorem tinyLiteralStepKey_null_of
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {ks : TinyKeyClientState}
    (hbyte : ks.st.cur.bytes ks.st.cur.i = 0x6E)
    (hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
      [0x6E, 0x75, 0x6C, 0x6C] = true)
    (hlen : ks.st.cur.i + 4 ≤ ks.st.cur.n)
    (hrun : ¬ (ks.st.cur.i + 4 < ks.st.cur.n ∧
      tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = false))
    {o : ObjId} {ks' : TinyKeyClientState}
    (hok : ops.newNone
      { ks with st := { ks.st with cur := { ks.st.cur with i := ks.st.cur.i + 4 } } } =
        (.ok o, ks')) :
    tinyLiteralStepKey S E ops ks = (.ok o, ks') := by
  unfold tinyLiteralStepKey
  dsimp only
  rw [if_neg (by omega : ¬ ks.st.cur.i ≥ ks.st.cur.n)]
  have htext : tinyLiteralTextFor (ks.st.cur.bytes ks.st.cur.i) =
      [0x6E, 0x75, 0x6C, 0x6C] := by
    rw [hbyte]
    decide
  rw [htext]
  simp only [List.length_cons, List.length_nil]
  rw [if_neg (by omega : ¬ ks.st.cur.i + 4 > ks.st.cur.n)]
  rw [if_neg (by simp [hmatch])]
  rw [if_neg hrun]
  rw [hbyte]
  rw [if_neg (by decide : ¬ (0x6E : UInt8) = 0x74)]
  rw [if_neg (by decide : ¬ (0x6E : UInt8) = 0x66)]
  rw [hok]
  rfl

theorem tinyValueFuel_literal_branch (fuel : Nat) :
    TinyLiteralBranch fuel := by
  intro m0 ks bs i v j hinv hitems herr hn hbytes hi hlit
  have hi_lt : i < bs.length := by
    have h : i < bs.length := by
      cases hb : bs[i]? with
      | none =>
          unfold tinyLiteral at hlit
          rw [hb] at hlit
          simp at hlit
      | some c =>
          exact (ByteString.getElem?_eq_some_iff.mp hb).1
    exact h
  have hcur_lt : ks.st.cur.i < ks.st.cur.n := by omega
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by omega
  have hlitOrig := hlit
  cases hb : bs[i]? with
  | none => simp [tinyLiteral, hb] at hlit
  | some c =>
    by_cases hc74 : c = 0x74
    · subst c
      have hlit0 : tinyLit bs i [0x74, 0x72, 0x75, 0x65] (.bool true) =
          some (v, j) := by
        simpa [tinyLiteral, hb] using hlitOrig
      have hlit := hlit0
      obtain ⟨hv, hp, hj⟩ := tinyLit_spec hlit
      subst hv
      simp only [List.length_cons, List.length_nil] at hj
      subst hj
      have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x74 := by
        rw [hbytes, hi]
        unfold tinyByteAt
        rw [hb]
        rfl
      have hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
          [0x74, 0x72, 0x75, 0x65] = true := by
        have h := tinyMatchBytesFrom_of_hasPrefix (bs := bs) (i := i) hp
        simpa [hbytes, hi] using h
      have hlen : ks.st.cur.i + 4 ≤ ks.st.cur.n := by
        have h := hasPrefix_length_le hp (by rw [literal_length]; decide)
        rw [literal_length] at h
        rw [hi, hn]
        simpa using h
      have hrun : ¬ (ks.st.cur.i + 4 < ks.st.cur.n ∧
          tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = false) := by
        rintro ⟨hlt4, hfalse⟩
        have hltb : i + 4 < bs.length := by rw [hi] at hlt4; omega
        have hsome : bs[i + 4]? = some (bs[i + 4]) :=
          ByteString.getElem?_eq_getElem
            (by simpa [ByteString.length_eq_size] using hltb)
        have hr := tinyLit_runEnd hlit0 hsome
        have hbytes4 : ks.st.cur.bytes (ks.st.cur.i + 4) = bs[i + 4] := by
          rw [hbytes, hi]
          unfold tinyByteAt
          rw [hsome]
          rfl
        have htrue : tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = true := by
          simpa [tinyIsRunEnd, hbytes4] using hr
        rw [htrue] at hfalse
        cases hfalse
      let ksPos := { ks with st := { ks.st with
        cur := { ks.st.cur with i := ks.st.cur.i + 4 } } }
      have hkeyPos : TinyKeyInvariant tinySingletons m0 ksPos :=
        tinyKeyInvariant_cursorPos hinv (by omega)
      let ksT : TinyKeyClientState :=
        { ksPos with st := { ksPos.st with
          inv := ksPos.st.inv.retainCachedModel tinySingletons.true } }
      obtain ⟨hokEq, hframe⟩ :=
        shippedTinyValueOps_spec.newTrue_eq (m0 := m0) (ks := ksPos) hkeyPos
      have hokEq' : shippedTinyValueOps.newTrue ksPos =
          (.ok tinySingletons.true, ksT) := hokEq
      have hstep : tinyLiteralStepKey tinySingletons dictEnv shippedTinyValueOps ks =
          (.ok tinySingletons.true, ksT) :=
        tinyLiteralStepKey_true_of (ops := shippedTinyValueOps) (ks := ks)
          hbyte hmatch hlen hrun hokEq'
      refine ⟨tinySingletons.true, ksT, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tinyValueFuel_literal_dispatch hguard hbyte (Or.inl rfl)]
        exact hstep
      · simp [ksT, ksPos, hi]
      · simp [ksT, ksPos, hn]
      · simp [ksT, ksPos, hbytes]
      · unfold TinyValueDenotes
        refine ParserValueDenotes.bool (S := tinySingletons) (m := Mem.empty)
          (st := tinyInvState ksT.st.inv) (o := tinySingletons.true) (b := true)
          rfl ?_
        exact cellIs_true_of_multiSafe hframe.1.tiny.multiSafe
    · by_cases hc66 : c = 0x66
      · subst c
        have hlit0 : tinyLit bs i [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool false) =
            some (v, j) := by
          simpa [tinyLiteral, hb, hc74] using hlitOrig
        have hlit := hlit0
        obtain ⟨hv, hp, hj⟩ := tinyLit_spec hlit
        subst hv
        simp only [List.length_cons, List.length_nil] at hj
        subst hj
        have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x66 := by
          rw [hbytes, hi]
          unfold tinyByteAt
          rw [hb]
          rfl
        have hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
            [0x66, 0x61, 0x6C, 0x73, 0x65] = true := by
          have h := tinyMatchBytesFrom_of_hasPrefix (bs := bs) (i := i) hp
          simpa [hbytes, hi] using h
        have hlen : ks.st.cur.i + 5 ≤ ks.st.cur.n := by
          have h := hasPrefix_length_le hp (by rw [literal_length]; decide)
          rw [literal_length] at h
          rw [hi, hn]
          simpa using h
        have hrun : ¬ (ks.st.cur.i + 5 < ks.st.cur.n ∧
            tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 5)) = false) := by
          rintro ⟨hlt5, hfalse⟩
          have hltb : i + 5 < bs.length := by rw [hi] at hlt5; omega
          have hsome : bs[i + 5]? = some (bs[i + 5]) :=
            ByteString.getElem?_eq_getElem
              (by simpa [ByteString.length_eq_size] using hltb)
          have hr := tinyLit_runEnd hlit0 hsome
          have hbytes5 : ks.st.cur.bytes (ks.st.cur.i + 5) = bs[i + 5] := by
            rw [hbytes, hi]
            unfold tinyByteAt
            rw [hsome]
            rfl
          have htrue : tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 5)) = true := by
            simpa [tinyIsRunEnd, hbytes5] using hr
          rw [htrue] at hfalse
          cases hfalse
        let ksPos := { ks with st := { ks.st with
          cur := { ks.st.cur with i := ks.st.cur.i + 5 } } }
        have hkeyPos : TinyKeyInvariant tinySingletons m0 ksPos :=
          tinyKeyInvariant_cursorPos hinv (by omega)
        let ksF : TinyKeyClientState :=
          { ksPos with st := { ksPos.st with
            inv := ksPos.st.inv.retainCachedModel tinySingletons.false } }
        obtain ⟨hokEq, hframe⟩ :=
          shippedTinyValueOps_spec.newFalse_eq (m0 := m0) (ks := ksPos) hkeyPos
        have hokEq' : shippedTinyValueOps.newFalse ksPos =
            (.ok tinySingletons.false, ksF) := hokEq
        have hstep : tinyLiteralStepKey tinySingletons dictEnv shippedTinyValueOps ks =
            (.ok tinySingletons.false, ksF) :=
          tinyLiteralStepKey_false_of (ops := shippedTinyValueOps) (ks := ks)
            hbyte hmatch hlen hrun hokEq'
        refine ⟨tinySingletons.false, ksF, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tinyValueFuel_literal_dispatch hguard hbyte (Or.inr (Or.inl rfl))]
          exact hstep
        · simp [ksF, ksPos, hi]
        · simp [ksF, ksPos, hn]
        · simp [ksF, ksPos, hbytes]
        · unfold TinyValueDenotes
          refine ParserValueDenotes.bool (S := tinySingletons) (m := Mem.empty)
            (st := tinyInvState ksF.st.inv) (o := tinySingletons.false) (b := false)
            rfl ?_
          exact cellIs_false_of_multiSafe hframe.1.tiny.multiSafe
      · by_cases hc6e : c = 0x6E
        · subst c
          have hlit0 : tinyLit bs i [0x6E, 0x75, 0x6C, 0x6C] .null =
              some (v, j) := by
            simpa [tinyLiteral, hb, hc74, hc66] using hlitOrig
          have hlit := hlit0
          obtain ⟨hv, hp, hj⟩ := tinyLit_spec hlit
          subst hv
          simp only [List.length_cons, List.length_nil] at hj
          subst hj
          have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x6E := by
            rw [hbytes, hi]
            unfold tinyByteAt
            rw [hb]
            rfl
          have hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
              [0x6E, 0x75, 0x6C, 0x6C] = true := by
            have h := tinyMatchBytesFrom_of_hasPrefix (bs := bs) (i := i) hp
            simpa [hbytes, hi] using h
          have hlen : ks.st.cur.i + 4 ≤ ks.st.cur.n := by
            have h := hasPrefix_length_le hp (by rw [literal_length]; decide)
            rw [literal_length] at h
            rw [hi, hn]
            simpa using h
          have hrun : ¬ (ks.st.cur.i + 4 < ks.st.cur.n ∧
              tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = false) := by
            rintro ⟨hlt4, hfalse⟩
            have hltb : i + 4 < bs.length := by rw [hi] at hlt4; omega
            have hsome : bs[i + 4]? = some (bs[i + 4]) :=
              ByteString.getElem?_eq_getElem
                (by simpa [ByteString.length_eq_size] using hltb)
            have hr := tinyLit_runEnd hlit0 hsome
            have hbytes4 : ks.st.cur.bytes (ks.st.cur.i + 4) = bs[i + 4] := by
              rw [hbytes, hi]
              unfold tinyByteAt
              rw [hsome]
              rfl
            have htrue : tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = true := by
              simpa [tinyIsRunEnd, hbytes4] using hr
            rw [htrue] at hfalse
            cases hfalse
          let ksPos := { ks with st := { ks.st with
            cur := { ks.st.cur with i := ks.st.cur.i + 4 } } }
          have hkeyPos : TinyKeyInvariant tinySingletons m0 ksPos :=
            tinyKeyInvariant_cursorPos hinv (by omega)
          let ksN : TinyKeyClientState :=
            { ksPos with st := { ksPos.st with
              inv := ksPos.st.inv.retainCachedModel tinySingletons.none } }
          obtain ⟨hokEq, hframe⟩ :=
            shippedTinyValueOps_spec.newNone_eq (m0 := m0) (ks := ksPos) hkeyPos
          have hokEq' : shippedTinyValueOps.newNone ksPos =
              (.ok tinySingletons.none, ksN) := hokEq
          have hstep : tinyLiteralStepKey tinySingletons dictEnv shippedTinyValueOps ks =
              (.ok tinySingletons.none, ksN) :=
            tinyLiteralStepKey_null_of (ops := shippedTinyValueOps) (ks := ks)
              hbyte hmatch hlen hrun hokEq'
          refine ⟨tinySingletons.none, ksN, ?_, ?_, ?_, ?_, ?_⟩
          · rw [tinyValueFuel_literal_dispatch hguard hbyte (Or.inr (Or.inr rfl))]
            exact hstep
          · simp [ksN, ksPos, hi]
          · simp [ksN, ksPos, hn]
          · simp [ksN, ksPos, hbytes]
          · unfold TinyValueDenotes
            refine ParserValueDenotes.nullObject (S := tinySingletons) (m := Mem.empty)
              (st := tinyInvState ksN.st.inv) (o := tinySingletons.none) rfl ?_
            exact cellIs_none_of_multiSafe hframe.1.tiny.multiSafe
        · exfalso
          have hbad := hlitOrig
          simp [tinyLiteral, hb, hc74, hc66, hc6e] at hbad

/-- The literal branch is discharged; the remaining contract is the string,
number, array and object branches at every fuel. -/
theorem TinyValueFuelValueSpec_of_remainingBranches
    (hstr : ∀ fuel : Nat, TinyStringBranch fuel)
    (hnum : ∀ fuel : Nat, TinyNumberBranch fuel)
    (harr : ∀ fuel : Nat, TinyValueFuelValueSpec fuel → TinyArrayBranch fuel)
    (hobj : ∀ fuel : Nat, TinyValueFuelValueSpec fuel → TinyObjectBranch fuel) :
    ∀ fuel : Nat, TinyValueFuelValueSpec fuel :=
  TinyValueFuelValueSpec_of_branches tinyValueFuel_literal_branch
    hstr hnum harr hobj

/-- Concrete source witness for the discharged literal branch: the shipped
`Tiny.value` on the document `true` returns the pinned `True` singleton at
cursor `4` with its `.bool true` denotation. -/
theorem witness_tinyValueFuel_literal_true :
    let bytes : List UInt8 := [0x74, 0x72, 0x75, 0x65]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 2 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 4 ∧ ks'.st.cur.n = 4 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.bool true) := by
  dsimp only
  let bytes : List UInt8 := [0x74, 0x72, 0x75, 0x65]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 4 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hlit : tinyLiteral b 0 = some (.bool true, 4) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hcn, -, hden⟩ :=
    tinyValueFuel_literal_branch 1 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (v := .bool true) (j := 4)
      hkey hitems herr hksn hbytes hksi hlit
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, literal_length, hlen]

#print axioms shippedTinyValueOps_spec
#print axioms tinyValueFuel_literal_branch
#print axioms TinyValueFuelValueSpec_of_branches
#print axioms TinyValueFuelValueSpec_of_remainingBranches
#print axioms witness_tinyValueFuel_literal_true

end Zjson.ParserProof.FusedRefinement
