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
body, including the singleton denotation, and the empty-array and empty-object
container bodies are discharged (`tinyValueFuel_array_empty_branch`,
`tinyValueFuel_object_empty_branch`).  The branch obligations carry the source
document bound (`bs.length ≤ tinyBoundBytes`) needed by the shipped method
contracts and the predecessor-fuel adequacy `fuel + i ≥ bs.length` needed by
container recursion; the residual source-level obligations are the general
string, number, array and object branches (`TinyStringBranch`,
`TinyNumberBranch`, `TinyArrayBranch`, `TinyObjectBranch`), including their
CPython heap content and frame preservation.  The model grammar derivation,
the grammar span bounds, and the source run/skip composition are proved here.
The shipped number digit, fraction and exponent loops are bridged to the
model scans (`tinyNumberDigitLoop_scanMantGo`,
`tinyNumberDigitLoop_scanFracGo`, `tinyNumberExpLoop_scanExpGo`), together
with the decimal digit-value fold and `takeWhile` scan normalizations, as
partial progress toward `TinyNumberBranch`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.TinyRunClosure
import Zjson.MemoryBridge.BuilderSourceWalls.TinyAcceptGrammar
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation
import Zjson.ParserProof.ModelFused.StringLaws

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
    bs.length ≤ tinyBoundBytes →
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
  have hboundB : bs.length ≤ tinyBoundBytes := by
    have hle : bs.length ≤ ModelFused.tinyBound := by
      rw [← hlenB]
      exact hbnd.2
    simpa [tinyBoundBytes_eq, ModelFused.tinyBound] using hle
  obtain ⟨o, ksv, hrun, hcurj, hcurN, hcurB, hden⟩ :=
    hspec hks0Inv hks0items hks0err hks0n hks0bytes hks0i hboundB
      hfuelcond hvalb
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


/-! ## Number scan bridges to the model scans -/

private theorem tinyIsDigit_eq_isDigit (c : UInt8) :
    tinyIsDigit c = isDigit c := by
  unfold tinyIsDigit isDigit
  by_cases h1 : (0x30 : UInt8) ≤ c <;> by_cases h2 : c ≤ (0x39 : UInt8) <;>
    simp [h1, h2]

private theorem tinyNumberDigitAccum_eq_stepMant (mant nd dg : Nat) (ov : Bool) :
    let a := tinyNumberDigitAccum mant nd dg ov
    let m := stepMant { mant := mant, nd := nd, overflow := ov, frac := 0 } dg
    a.1 = m.mant ∧ a.2 = m.overflow ∧ m.nd = nd + 1 ∧ m.frac = 0 := by
  unfold tinyNumberDigitAccum stepMant tinyU64Max
  by_cases h19 : nd < 19
  · simp [h19]
  · simp only [h19, ↓reduceIte]
    cases ov
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h : (2 ^ 64 - 1 - dg) / 10 < mant
      · simp [h]
      · simp [h]
    · simp

private theorem stepMant_frac_set (st : NumState) (f : Nat) (dg : Nat) :
    stepMant { st with frac := f } dg = { stepMant st dg with frac := f } := by
  unfold stepMant
  by_cases h19 : st.nd < 19
  · simp [h19]
  · simp only [h19, ↓reduceIte]
    cases hv : st.overflow
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h : st.mant > (18446744073709551615 - dg) / 10
      · simp [h]
      · simp [h]
    · simp

private theorem toList_drop_length_eq (bs : Bytes) (i : Nat) (hi : i ≤ bs.length) :
    (bs.drop i).toList.length = bs.length - i := by
  rw [ByteString.toList_drop, List.length_drop, ByteString.toList_length,
    ← ByteString.length_eq_size]

private theorem tinyByteAt_eq_head {bs : Bytes} {i : Nat} {b : UInt8} {rest : List UInt8}
    (h : (bs.drop i).toList = b :: rest) :
    i < bs.length ∧ tinyByteAt bs i = b := by
  have hb : bs[i]? = some b := by
    rw [← ByteString.head?_drop, ByteString.head?_toList, h]
    rfl
  exact ⟨(ByteString.getElem?_eq_some_iff.mp hb).1, by simp [tinyByteAt, hb]⟩

private theorem tinyNumberDigitLoop_scanMantGo (bs : Bytes) :
    ∀ (fuel i mant nd : Nat) (ov : Bool) (rest : List UInt8),
      i ≤ bs.length → bs.length ≤ fuel + i →
      rest = (bs.drop i).toList →
      let out := tinyNumberDigitLoop (tinyByteAt bs) bs.length fuel i mant nd ov
      let ms := scanMantGo i { mant := mant, nd := nd, overflow := ov, frac := 0 } rest
      out.1 = ms.2 ∧ out.1 = i + out.2.2.2.2 ∧
      out.2.1 = ms.1.mant ∧ out.2.2.1 = ms.1.nd ∧ out.2.2.2.1 = ms.1.overflow := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd ov rest hi hfuel hrest
      have hlen : rest.length ≤ 0 := by
        rw [hrest, toList_drop_length_eq bs i hi]
        omega
      have hrestNil : rest = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hrestNil
      have hdrop : (bs.drop i).toList = [] := hrest.symm
      rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
        ← ByteString.length_eq_size] at hdrop
      have hiEq : i = bs.length := by omega
      have hinlt : ¬ i < bs.length := by omega
      dsimp only
      simp [tinyNumberDigitLoop, scanMantGo, hinlt, ByteString.length_eq_size, hiEq]
  | succ f ih =>
      intro i mant nd ov rest hi hfuel hrest
      dsimp only
      by_cases hnil : rest = []
      · subst hnil
        have hdrop : (bs.drop i).toList = [] := hrest.symm
        rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
          ← ByteString.length_eq_size] at hdrop
        have hiEq : i = bs.length := by omega
        have hinlt : ¬ i < bs.length := by omega
        simp [tinyNumberDigitLoop, scanMantGo, hinlt, ByteString.length_eq_size, hiEq]
      · obtain ⟨b, rest1, hcons⟩ : ∃ b rest1, rest = b :: rest1 := by
          cases rest with
          | nil => contradiction
          | cons b rest1 => exact ⟨b, rest1, rfl⟩
        rw [hcons] at hrest ⊢
        have hlist : (bs.drop i).toList = b :: rest1 := by rw [← hrest]
        have hb := tinyByteAt_eq_head hlist
        obtain ⟨hilt, hbyte⟩ := hb
        have htail : rest1 = (bs.drop (i + 1)).toList := toList_drop_inv hlist
        have hi1le : i + 1 ≤ bs.length := Nat.succ_le_of_lt hilt
        have hfuel1 : bs.length ≤ f + (i + 1) := by omega
        by_cases hdig : isDigit b = true
        · have hdigSrc : tinyIsDigit b = true := by
            rw [tinyIsDigit_eq_isDigit, hdig]
          have hcondStd : i < bs.length ∧ tinyIsDigit b = true := ⟨hilt, hdigSrc⟩
          have hSrc : tinyNumberDigitLoop (tinyByteAt bs) bs.length (f + 1) i mant nd ov =
              (let r := tinyNumberDigitLoop (tinyByteAt bs) bs.length f (i + 1)
                  (tinyNumberDigitAccum mant nd (b.toNat - 0x30) ov).1 (nd + 1)
                  (tinyNumberDigitAccum mant nd (b.toNat - 0x30) ov).2;
               (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2 + 1)) := by
            simp only [tinyNumberDigitLoop, hbyte]
            rw [if_pos hcondStd]
          have hMdl : scanMantGo i { mant := mant, nd := nd, overflow := ov, frac := 0 }
                (b :: rest1) =
              (let st1 := stepMant { mant := mant, nd := nd, overflow := ov, frac := 0 }
                  (b.toNat - 0x30);
               scanMantGo (i + 1) st1 rest1) := by
            simp only [scanMantGo]
            rw [if_pos hdig]
          rw [hSrc, hMdl]
          dsimp only
          generalize hm1 : stepMant { mant := mant, nd := nd, overflow := ov, frac := 0 }
            (b.toNat - 0x30) = m1
          rcases m1 with ⟨mm, mnd, mov, mfr⟩
          have hstep := tinyNumberDigitAccum_eq_stepMant mant nd (b.toNat - 0x30) ov
          dsimp only at hstep
          rw [hm1] at hstep
          dsimp only at hstep
          obtain ⟨hsm, hsov, hnd, hfr⟩ := hstep
          subst mfr
          have hrec := ih (i + 1) mm mnd mov rest1
            hi1le hfuel1 htail
          dsimp only at hrec
          rw [hsm, ← hnd, hsov]
          exact ⟨hrec.1, by rw [hrec.2.1]; omega,
            hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
        · have hdigFalse : isDigit b = false := by
            cases h : isDigit b <;> simp_all
          have hdigSrcB : tinyIsDigit b = false := by
            rw [tinyIsDigit_eq_isDigit]; exact hdigFalse
          have hcondStd : ¬ (i < bs.length ∧ tinyIsDigit b = true) := by
            intro hh; rw [hdigSrcB] at hh; simp at hh
          have hSrc : tinyNumberDigitLoop (tinyByteAt bs) bs.length (f + 1) i mant nd ov =
              (i, mant, nd, ov, 0) := by
            simp only [tinyNumberDigitLoop, hbyte]
            rw [if_neg hcondStd]
          have hMdl : scanMantGo i { mant := mant, nd := nd, overflow := ov, frac := 0 }
                (b :: rest1) =
              ({ mant := mant, nd := nd, overflow := ov, frac := 0 }, i) := by
            simp only [scanMantGo]
            rw [if_neg (by simp [hdigFalse])]
          rw [hSrc, hMdl]
          simp

private theorem tinyNumberDigitLoop_scanFracGo (bs : Bytes) :
    ∀ (fuel i mant nd : Nat) (ov : Bool) (frac : Nat) (rest : List UInt8),
      i ≤ bs.length → bs.length ≤ fuel + i →
      rest = (bs.drop i).toList →
      let out := tinyNumberDigitLoop (tinyByteAt bs) bs.length fuel i mant nd ov
      let ms := scanFracGo i { mant := mant, nd := nd, overflow := ov, frac := frac } rest
      out.1 = ms.2 ∧ out.1 = i + out.2.2.2.2 ∧
      out.2.1 = ms.1.mant ∧ out.2.2.1 = ms.1.nd ∧
      out.2.2.2.1 = ms.1.overflow ∧ ms.1.frac = frac + out.2.2.2.2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd ov frac rest hi hfuel hrest
      have hlen : rest.length ≤ 0 := by
        rw [hrest, toList_drop_length_eq bs i hi]
        omega
      have hrestNil : rest = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hrestNil
      have hdrop : (bs.drop i).toList = [] := hrest.symm
      rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
        ← ByteString.length_eq_size] at hdrop
      have hiEq : i = bs.length := by omega
      have hinlt : ¬ i < bs.length := by omega
      dsimp only
      simp [tinyNumberDigitLoop, scanFracGo, hinlt, ByteString.length_eq_size, hiEq]
  | succ f ih =>
      intro i mant nd ov frac rest hi hfuel hrest
      dsimp only
      by_cases hnil : rest = []
      · subst hnil
        have hdrop : (bs.drop i).toList = [] := hrest.symm
        rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
          ← ByteString.length_eq_size] at hdrop
        have hiEq : i = bs.length := by omega
        have hinlt : ¬ i < bs.length := by omega
        simp [tinyNumberDigitLoop, scanFracGo, hinlt, ByteString.length_eq_size, hiEq]
      · obtain ⟨b, rest1, hcons⟩ : ∃ b rest1, rest = b :: rest1 := by
          cases rest with
          | nil => contradiction
          | cons b rest1 => exact ⟨b, rest1, rfl⟩
        rw [hcons] at hrest ⊢
        have hlist : (bs.drop i).toList = b :: rest1 := by rw [← hrest]
        have hb := tinyByteAt_eq_head hlist
        obtain ⟨hilt, hbyte⟩ := hb
        have htail : rest1 = (bs.drop (i + 1)).toList := toList_drop_inv hlist
        have hi1le : i + 1 ≤ bs.length := Nat.succ_le_of_lt hilt
        have hfuel1 : bs.length ≤ f + (i + 1) := by omega
        by_cases hdig : isDigit b = true
        · have hdigSrc : tinyIsDigit b = true := by
            rw [tinyIsDigit_eq_isDigit, hdig]
          have hcondStd : i < bs.length ∧ tinyIsDigit b = true := ⟨hilt, hdigSrc⟩
          have hSrc : tinyNumberDigitLoop (tinyByteAt bs) bs.length (f + 1) i mant nd ov =
              (let r := tinyNumberDigitLoop (tinyByteAt bs) bs.length f (i + 1)
                  (tinyNumberDigitAccum mant nd (b.toNat - 0x30) ov).1 (nd + 1)
                  (tinyNumberDigitAccum mant nd (b.toNat - 0x30) ov).2;
               (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2 + 1)) := by
            simp only [tinyNumberDigitLoop, hbyte]
            rw [if_pos hcondStd]
          have hMdl : scanFracGo i { mant := mant, nd := nd, overflow := ov, frac := frac }
                (b :: rest1) =
              (let st1 := stepFrac { mant := mant, nd := nd, overflow := ov, frac := frac }
                  (b.toNat - 0x30);
               scanFracGo (i + 1) st1 rest1) := by
            simp only [scanFracGo]
            rw [if_pos hdig]
          rw [hSrc, hMdl]
          dsimp only
          generalize hm1 : stepMant { mant := mant, nd := nd, overflow := ov, frac := 0 }
            (b.toNat - 0x30) = m1
          rcases m1 with ⟨mm, mnd, mov, mfr⟩
          generalize hsf : stepFrac { mant := mant, nd := nd, overflow := ov, frac := frac }
            (b.toNat - 0x30) = sf
          have hstep := tinyNumberDigitAccum_eq_stepMant mant nd (b.toNat - 0x30) ov
          dsimp only at hstep
          rw [hm1] at hstep
          dsimp only at hstep
          obtain ⟨hsm, hsov, hnd, hfr⟩ := hstep
          subst mfr
          have hsfEq : sf = { mant := mm, nd := mnd, overflow := mov, frac := frac + 1 } := by
            rw [← hsf]
            unfold stepFrac
            rw [show ({ mant := mant, nd := nd, overflow := ov, frac := frac } : NumState) =
                { ({ mant := mant, nd := nd, overflow := ov, frac := 0 } : NumState)
                  with frac := frac } by rfl]
            rw [stepMant_frac_set, hm1]
          subst hsfEq
          have hrec := ih (i + 1) mm mnd mov (frac + 1) rest1
            hi1le hfuel1 htail
          dsimp only at hrec
          rw [hsm, ← hnd, hsov]
          refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2.1,
            hrec.2.2.2.2.1, ?_⟩
          · rw [hrec.2.1]; omega
          · rw [hrec.2.2.2.2.2]; omega
        · have hdigFalse : isDigit b = false := by
            cases h : isDigit b <;> simp_all
          have hdigSrcB : tinyIsDigit b = false := by
            rw [tinyIsDigit_eq_isDigit]; exact hdigFalse
          have hcondStd : ¬ (i < bs.length ∧ tinyIsDigit b = true) := by
            intro hh; rw [hdigSrcB] at hh; simp at hh
          have hSrc : tinyNumberDigitLoop (tinyByteAt bs) bs.length (f + 1) i mant nd ov =
              (i, mant, nd, ov, 0) := by
            simp only [tinyNumberDigitLoop, hbyte]
            rw [if_neg hcondStd]
          have hMdl : scanFracGo i { mant := mant, nd := nd, overflow := ov, frac := frac }
                (b :: rest1) =
              ({ mant := mant, nd := nd, overflow := ov, frac := frac }, i) := by
            simp only [scanFracGo]
            rw [if_neg (by simp [hdigFalse])]
          rw [hSrc, hMdl]
          simp

private theorem tinyNumberExpLoop_scanExpGo (bs : Bytes) :
    ∀ (fuel i e : Nat) (big : Bool) (rest : List UInt8),
      i ≤ bs.length → bs.length ≤ fuel + i →
      (big = true → 100000 ≤ e) →
      rest = (bs.drop i).toList →
      let out := tinyNumberExpLoop (tinyByteAt bs) bs.length fuel i e big
      let ms := scanExpGo i e big rest
      out.1 = ms.2.2 ∧ out.2.1 = ms.1 ∧ out.2.2 = ms.2.1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i e big rest hi hfuel hinv hrest
      have hlen : rest.length ≤ 0 := by
        rw [hrest, toList_drop_length_eq bs i hi]
        omega
      have hrestNil : rest = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hrestNil
      have hdrop : (bs.drop i).toList = [] := hrest.symm
      rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
        ← ByteString.length_eq_size] at hdrop
      have hiEq : i = bs.length := by omega
      dsimp only
      simp [tinyNumberExpLoop, scanExpGo, ByteString.length_eq_size, hiEq]
  | succ f ih =>
      intro i e big rest hi hfuel hinv hrest
      dsimp only
      by_cases hnil : rest = []
      · subst hnil
        have hdrop : (bs.drop i).toList = [] := hrest.symm
        rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
          ← ByteString.length_eq_size] at hdrop
        have hiEq : i = bs.length := by omega
        simp [tinyNumberExpLoop, scanExpGo, ByteString.length_eq_size, hiEq]
      · obtain ⟨b, rest1, hcons⟩ : ∃ b rest1, rest = b :: rest1 := by
          cases rest with
          | nil => contradiction
          | cons b rest1 => exact ⟨b, rest1, rfl⟩
        rw [hcons] at hrest ⊢
        have hlist : (bs.drop i).toList = b :: rest1 := by rw [← hrest]
        have hb := tinyByteAt_eq_head hlist
        obtain ⟨hilt, hbyte⟩ := hb
        have htail : rest1 = (bs.drop (i + 1)).toList := toList_drop_inv hlist
        have hi1le : i + 1 ≤ bs.length := Nat.succ_le_of_lt hilt
        have hfuel1 : bs.length ≤ f + (i + 1) := by omega
        by_cases hdig : isDigit b = true
        · have hdigSrc : tinyIsDigit b = true := by
            rw [tinyIsDigit_eq_isDigit, hdig]
          have hcondStd : i < bs.length ∧ tinyIsDigit b = true := ⟨hilt, hdigSrc⟩
          by_cases hbig : big = true
          · have hege : 100000 ≤ e := hinv hbig
            have hSrc : tinyNumberExpLoop (tinyByteAt bs) bs.length (f + 1) i e big =
                tinyNumberExpLoop (tinyByteAt bs) bs.length f (i + 1) e true := by
              simp only [tinyNumberExpLoop, hbyte]
              rw [if_pos hcondStd]
              rw [if_neg (show ¬ e < 100000 by omega)]
            have hMdl : scanExpGo i e big (b :: rest1) =
                scanExpGo (i + 1) e true rest1 := by
              simp only [scanExpGo]
              rw [if_pos hdig, if_pos hbig]
            rw [hSrc, hMdl]
            exact ih (i + 1) e true rest1 hi1le hfuel1 (by intro _; exact hege) htail
          · have hbigFalse : big = false := by cases big <;> simp_all
            by_cases hlt : e < 100000
            · have hSrc : tinyNumberExpLoop (tinyByteAt bs) bs.length (f + 1) i e big =
                  tinyNumberExpLoop (tinyByteAt bs) bs.length f (i + 1)
                    (e * 10 + (b.toNat - 0x30)) big := by
                simp only [tinyNumberExpLoop, hbyte]
                rw [if_pos hcondStd, if_pos hlt]
              have hMdl : scanExpGo i e big (b :: rest1) =
                  scanExpGo (i + 1) (e * 10 + (b.toNat - 0x30)) false rest1 := by
                simp only [scanExpGo]
                rw [if_pos hdig, if_neg (by simp [hbigFalse]), if_pos hlt]
              rw [hSrc, hMdl, hbigFalse]
              exact ih (i + 1) (e * 10 + (b.toNat - 0x30)) false rest1
                hi1le hfuel1 (by intro hh; cases hh) htail
            · have hSrc : tinyNumberExpLoop (tinyByteAt bs) bs.length (f + 1) i e big =
                  tinyNumberExpLoop (tinyByteAt bs) bs.length f (i + 1) e true := by
                simp only [tinyNumberExpLoop, hbyte]
                rw [if_pos hcondStd, if_neg (show ¬ e < 100000 from hlt)]
              have hMdl : scanExpGo i e big (b :: rest1) =
                  scanExpGo (i + 1) e true rest1 := by
                simp only [scanExpGo]
                rw [if_pos hdig, if_neg (by simp [hbigFalse]),
                  if_neg (show ¬ e < 100000 from hlt)]
              rw [hSrc, hMdl]
              exact ih (i + 1) e true rest1 hi1le hfuel1
                (by intro _; omega) htail
        · have hdigFalse : isDigit b = false := by
            cases h : isDigit b <;> simp_all
          have hdigSrcB : tinyIsDigit b = false := by
            rw [tinyIsDigit_eq_isDigit]; exact hdigFalse
          have hcondStd : ¬ (i < bs.length ∧ tinyIsDigit b = true) := by
            intro hh; rw [hdigSrcB] at hh; simp at hh
          have hSrc : tinyNumberExpLoop (tinyByteAt bs) bs.length (f + 1) i e big =
              (i, e, big) := by
            simp only [tinyNumberExpLoop, hbyte]
            rw [if_neg hcondStd]
          have hMdl : scanExpGo i e big (b :: rest1) = (e, big, i) := by
            simp only [scanExpGo]
            rw [if_neg (by simp [hdigFalse])]
          rw [hSrc, hMdl]
          simp

private theorem decimalDigitsValueAux_eq_foldl (acc : Nat) (ds : List UInt8) :
    decimalDigitsValueAux acc ds =
      ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) acc := by
  induction ds generalizing acc with
  | nil => rfl
  | cons b rest ih =>
      change decimalDigitsValueAux (acc * 10 + (b.toNat - 0x30)) rest =
        List.foldl (fun a b => a * 10 + (b.toNat - 0x30))
          (acc * 10 + (b.toNat - 0x30)) rest
      exact ih (acc * 10 + (b.toNat - 0x30))

private theorem decimalDigitsValue_eq_foldl (ds : List UInt8) :
    decimalDigitsValue ds =
      ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) 0 := by
  simpa [decimalDigitsValue] using decimalDigitsValueAux_eq_foldl 0 ds

private theorem scanMantGo_eq_takeWhile (rest : List UInt8) (i : Nat) (st : NumState) :
    scanMantGo i st rest =
      ((rest.takeWhile isDigit).foldl
        (fun st b => stepMant st (b.toNat - 0x30)) st,
       i + (rest.takeWhile isDigit).length) := by
  induction rest generalizing i st with
  | nil => simp [scanMantGo]
  | cons b t ih =>
      by_cases hd : isDigit b = true
      · simp only [scanMantGo, hd, List.takeWhile_cons, ↓reduceIte, List.length_cons]
        rw [ih (i + 1) (stepMant st (b.toNat - 0x30))]
        ac_rfl
      · have hd' : isDigit b = false := by cases h : isDigit b <;> simp_all
        simp [scanMantGo, hd', List.takeWhile_cons, hd']

private theorem scanFracGo_eq_takeWhile (rest : List UInt8) (i : Nat) (st : NumState) :
    scanFracGo i st rest =
      ((rest.takeWhile isDigit).foldl
        (fun st b => stepFrac st (b.toNat - 0x30)) st,
       i + (rest.takeWhile isDigit).length) := by
  induction rest generalizing i st with
  | nil => simp [scanFracGo]
  | cons b t ih =>
      by_cases hd : isDigit b = true
      · simp only [scanFracGo, hd, List.takeWhile_cons, ↓reduceIte, List.length_cons]
        rw [ih (i + 1) (stepFrac st (b.toNat - 0x30))]
        ac_rfl
      · have hd' : isDigit b = false := by cases h : isDigit b <;> simp_all
        simp [scanFracGo, hd', List.takeWhile_cons, hd']

private theorem scanExpGo_big_mono (rest : List UInt8) (i e : Nat) :
    (scanExpGo i e true rest).2.1 = true := by
  induction rest generalizing i e with
  | nil => rfl
  | cons b t ih =>
      by_cases hd : isDigit b = true
      · simp only [scanExpGo]
        rw [if_pos hd]
        exact ih (i + 1) e
      · have hdn : ¬ (isDigit b = true) := hd
        simp only [scanExpGo]
        rw [if_neg hdn]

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
    bs.length ≤ tinyBoundBytes →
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
    bs.length ≤ tinyBoundBytes →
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
    bs.length ≤ tinyBoundBytes →
    fuel + i ≥ bs.length →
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
    bs.length ≤ tinyBoundBytes →
    fuel + i ≥ bs.length →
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
      intro m0 ks bs i v j hinv hitems herr hn hbytes hi hbound hfuel hval
      have hlt := hval.lt_length
      omega
  | succ fuel ih =>
      intro m0 ks bs i v j hinv hitems herr hn hbytes hi hbound hfuel hval
      cases hval with
      | literal hlitbm =>
          exact hlit fuel hinv hitems herr hn hbytes hi hlitbm
      | string hquote hstrbm =>
          exact hstr fuel hinv hitems herr hn hbytes hi hbound hquote hstrbm
      | number hstart hnumbm =>
          exact hnum fuel hinv hitems herr hn hbytes hi hbound hstart hnumbm
      | array hbrack hbody =>
          exact harr fuel ih hinv hitems herr hn hbytes hi hbound
            (by omega) hbrack hbody
      | object hbrace hbody =>
          exact hobj fuel ih hinv hitems herr hn hbytes hi hbound
            (by omega) hbrace hbody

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

/-! ## Source-model plumbing for the remaining branches -/

private theorem tinyFoldlMaxAcc_le (l : List Nat) (acc : Nat) :
    acc ≤ l.foldl (fun a b => Nat.max a b) acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons a rest ih =>
      rw [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left acc a) (ih (Nat.max acc a))

private theorem tinyFoldlMaxMono (l : List Nat) {acc₁ acc₂ : Nat}
    (h : acc₁ ≤ acc₂) :
    l.foldl (fun a b => Nat.max a b) acc₁ ≤
      l.foldl (fun a b => Nat.max a b) acc₂ := by
  induction l generalizing acc₁ acc₂ with
  | nil => exact h
  | cons a rest ih =>
      rw [List.foldl_cons, List.foldl_cons]
      exact ih (Nat.max_le.mpr
        ⟨Nat.le_trans h (Nat.le_max_left acc₂ a), Nat.le_max_right acc₂ a⟩)

private theorem tinyFoldlMaxMem (l : List Nat) (x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl (fun a b => Nat.max a b) 0 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hx with hxa | hxr
      · rw [hxa]
        exact Nat.le_trans (Nat.le_max_right 0 a)
          (tinyFoldlMaxAcc_le rest (Nat.max 0 a))
      · exact Nat.le_trans (ih hxr)
          (tinyFoldlMaxMono rest (Nat.le_max_left 0 a))

private theorem tinyFreshObjId_gt_local {s : Invocation} {x : ObjId}
    (hx : x ∈ s.heap.objects) : x < freshObjId s := by
  unfold freshObjId
  exact Nat.lt_succ_of_le (tinyFoldlMaxMem s.heap.objects x hx)

private theorem tinyFreshObjId_notMemObjects_local {s : Invocation} :
    freshObjId s ∉ s.heap.objects := by
  intro hx
  exact Nat.lt_irrefl _ (tinyFreshObjId_gt_local hx)

private theorem heap_lookup_fresh_alloc (s : Invocation) (obj : PyObject) :
    (s.alloc (freshObjId s) obj).heap.lookup (freshObjId s) =
      some { obj := obj, refcnt := 1, immortal := false } := by
  unfold Invocation.alloc
  rw [Heap.lookup_append_of_none
    (Heap.lookup_eq_none_of_not_mem_objects tinyFreshObjId_notMemObjects_local)]
  simp

private theorem listInstall_fresh_empty_cell (s : Invocation) :
    ∃ c : HeapObject,
      (listInstall (s.alloc (freshObjId s) (.list []))
        (freshObjId s) []).heap.lookup (freshObjId s) = some c ∧
      c.obj = .list [] := by
  have hlook0 := heap_lookup_fresh_alloc s (.list [])
  refine ⟨{ obj := .list [], refcnt := 1, immortal := false }, ?_, rfl⟩
  unfold listInstall
  rw [Heap.lookup_modify_map_some _ _ _ hlook0]
  simp [listSlotChildren]

private theorem alloc_fresh_dict_cell (s : Invocation) :
    ∃ c : HeapObject,
      (s.alloc (freshObjId s) (.dict [])).heap.lookup (freshObjId s) = some c ∧
      c.obj = .dict [] := by
  have hlook0 := heap_lookup_fresh_alloc s (.dict [])
  exact ⟨_, hlook0, rfl⟩

private theorem shipped_newList_eq (ks : TinyKeyClientState)
    (slots : List (Option ObjId)) :
    shippedTinyValueOps.newList ks slots =
      (.ok (freshObjId ks.st.inv),
       { ks with st := { ks.st with
           inv := listInstall
             (ks.st.inv.alloc (freshObjId ks.st.inv) (.list []))
             (freshObjId ks.st.inv) slots,
           items := [] } }) := by
  rfl

private theorem shipped_newDict_empty_eq (ks : TinyKeyClientState) :
    shippedTinyValueOps.newDict ks [] =
      (.ok (freshObjId ks.st.inv),
       { ks with st := { ks.st with
           inv := ks.st.inv.alloc (freshObjId ks.st.inv) (.dict []),
           items := [] } }) := by
  rfl

private theorem tinyContainerAdvance_cursor (ks : TinyKeyClientState) (k : Nat) :
    (tinyContainerAdvance ks k).st.cur.i = ks.st.cur.i + k := rfl

private theorem tinyContainerSkipWs_cursor {ks : TinyKeyClientState}
    {bs : Bytes} (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length) (hi : ks.st.cur.i ≤ ks.st.cur.n) :
    (tinyContainerSkipWs ks).st.cur.i = skipFrom bs ks.st.cur.i := by
  unfold tinyContainerSkipWs tinySkipWsStep
  dsimp only
  exact tinySkipWsModel_eq_skipFrom ks.st.cur.bytes bs hbytes
    ks.st.cur.n ks.st.cur.i hn hi

private theorem tinyArrayStep_empty_eq
    (value : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState)
    {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hi : ks.st.cur.i = i)
    (hbracket : bs[i]? = some 0x5B)
    (hclosing : bs[skipFrom bs (i + 1)]? = some 0x5D) :
    tinyArrayStep tinySingletons dictEnv shippedTinyValueOps value ks =
      tinyContainerEmptyResult
        (shippedTinyValueOps.newList
          (tinyContainerAdvance
            (tinyContainerSkipWs (tinyContainerAdvance ks 1)) 1) []) := by
  have hOpenI : (tinyContainerAdvance ks 1).st.cur.i = i + 1 := by
    rw [tinyContainerAdvance_cursor, hi]
  have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
    simpa [tinyContainerAdvance] using hn
  have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
    simpa [tinyContainerAdvance] using hbytes
  have hOpenPos : (tinyContainerAdvance ks 1).st.cur.i ≤
      (tinyContainerAdvance ks 1).st.cur.n := by
    rw [hOpenI, hOpenN]
    exact Nat.succ_le_of_lt (ByteString.getElem?_eq_some_iff.mp hbracket).1
  have hWsI : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.i =
      skipFrom bs (i + 1) := by
    have h := tinyContainerSkipWs_cursor (ks := tinyContainerAdvance ks 1)
      hOpenB hOpenN hOpenPos
    simpa [hOpenI] using h
  have hWsN : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.n =
      bs.length := by
    simpa [tinyContainerSkipWs, tinySkipWsStep] using hOpenN
  have hWsB : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.bytes =
      tinyByteAt bs := by
    simpa [tinyContainerSkipWs, tinySkipWsStep] using hOpenB
  have hcond : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.i <
        (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.n ∧
      tinyContainerByte (tinyContainerSkipWs (tinyContainerAdvance ks 1)) = 0x5D := by
    rw [hWsI, hWsN]
    refine ⟨(ByteString.getElem?_eq_some_iff.mp hclosing).1, ?_⟩
    unfold tinyContainerByte
    rw [hWsB, hWsI]
    unfold tinyByteAt
    rw [hclosing]
    rfl
  unfold tinyArrayStep
  dsimp only
  rw [if_pos hcond]

private theorem tinyObjectStep_empty_eq
    (value stringKey : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState)
    {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hi : ks.st.cur.i = i)
    (hbrace : bs[i]? = some 0x7B)
    (hclosing : bs[skipFrom bs (i + 1)]? = some 0x7D) :
    tinyObjectStep tinySingletons dictEnv shippedTinyValueOps value stringKey ks =
      tinyContainerEmptyResult
        (shippedTinyValueOps.newDict
          (tinyContainerAdvance
            (tinyContainerSkipWs (tinyContainerAdvance ks 1)) 1) []) := by
  have hOpenI : (tinyContainerAdvance ks 1).st.cur.i = i + 1 := by
    rw [tinyContainerAdvance_cursor, hi]
  have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
    simpa [tinyContainerAdvance] using hn
  have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
    simpa [tinyContainerAdvance] using hbytes
  have hOpenPos : (tinyContainerAdvance ks 1).st.cur.i ≤
      (tinyContainerAdvance ks 1).st.cur.n := by
    rw [hOpenI, hOpenN]
    exact Nat.succ_le_of_lt (ByteString.getElem?_eq_some_iff.mp hbrace).1
  have hWsI : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.i =
      skipFrom bs (i + 1) := by
    have h := tinyContainerSkipWs_cursor (ks := tinyContainerAdvance ks 1)
      hOpenB hOpenN hOpenPos
    simpa [hOpenI] using h
  have hWsN : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.n =
      bs.length := by
    simpa [tinyContainerSkipWs, tinySkipWsStep] using hOpenN
  have hWsB : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.bytes =
      tinyByteAt bs := by
    simpa [tinyContainerSkipWs, tinySkipWsStep] using hOpenB
  have hcond : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.i <
        (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.n ∧
      tinyContainerByte (tinyContainerSkipWs (tinyContainerAdvance ks 1)) = 0x7D := by
    rw [hWsI, hWsN]
    refine ⟨(ByteString.getElem?_eq_some_iff.mp hclosing).1, ?_⟩
    unfold tinyContainerByte
    rw [hWsB, hWsI]
    unfold tinyByteAt
    rw [hclosing]
    rfl
  unfold tinyObjectStep
  dsimp only
  rw [if_pos hcond]

private theorem tinyValueFuel_dispatch_array
    {fuel : Nat} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hn : ks.st.cur.n = bs.length) (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hi : ks.st.cur.i = i)
    (hbracket : bs[i]? = some 0x5B) :
    tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
      tinyArrayStep tinySingletons dictEnv shippedTinyValueOps
        (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel) ks := by
  have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x5B := by
    rw [hbytes, hi]
    unfold tinyByteAt
    rw [hbracket]
    rfl
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]
    exact Nat.not_le.mpr (ByteString.getElem?_eq_some_iff.mp hbracket).1
  unfold tinyValueFuel
  rw [if_neg hguard, hbyte]
  simp only [show (0x5B : UInt8) ≠ 0x7B by decide, if_false, if_true]

private theorem tinyValueFuel_dispatch_object
    {fuel : Nat} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hn : ks.st.cur.n = bs.length) (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hi : ks.st.cur.i = i)
    (hbrace : bs[i]? = some 0x7B) :
    tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
      tinyObjectStep tinySingletons dictEnv shippedTinyValueOps
        (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
        (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true) ks := by
  have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x7B := by
    rw [hbytes, hi]
    unfold tinyByteAt
    rw [hbrace]
    rfl
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]
    exact Nat.not_le.mpr (ByteString.getElem?_eq_some_iff.mp hbrace).1
  unfold tinyValueFuel
  rw [if_neg hguard, hbyte]
  simp only [if_true]

private theorem tinyValueFuel_array_empty
    (fuel : Nat) {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hn : ks.st.cur.n = bs.length)
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hi : ks.st.cur.i = i)
    (hbracket : bs[i]? = some 0x5B)
    (hclosing : bs[skipFrom bs (i + 1)]? = some 0x5D) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = skipFrom bs (i + 1) + 1 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.array []) := by
  have hstep := tinyValueFuel_dispatch_array (fuel := fuel) hn hbytes hi hbracket
  let ksWs := tinyContainerSkipWs (tinyContainerAdvance ks 1)
  let ksClose := tinyContainerAdvance ksWs 1
  let o := freshObjId ksClose.st.inv
  let ksL := { ksClose with st := { ksClose.st with
      inv := listInstall (ksClose.st.inv.alloc o (.list [])) o [],
      items := [] } }
  let ksFin := tinyContainerClearItems ksL
  have hWsI : ksWs.st.cur.i = skipFrom bs (i + 1) := by
    have hOpenI : (tinyContainerAdvance ks 1).st.cur.i = i + 1 := by
      rw [tinyContainerAdvance_cursor, hi]
    have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
      simpa [tinyContainerAdvance] using hn
    have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
      simpa [tinyContainerAdvance] using hbytes
    have hOpenPos : (tinyContainerAdvance ks 1).st.cur.i ≤
        (tinyContainerAdvance ks 1).st.cur.n := by
      rw [hOpenI, hOpenN]
      exact Nat.succ_le_of_lt (ByteString.getElem?_eq_some_iff.mp hbracket).1
    have h := tinyContainerSkipWs_cursor (ks := tinyContainerAdvance ks 1)
      hOpenB hOpenN hOpenPos
    simpa [ksWs, hOpenI] using h
  have hWsN : ksWs.st.cur.n = bs.length := by
    have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
      simpa [tinyContainerAdvance] using hn
    simpa [ksWs, tinyContainerSkipWs, tinySkipWsStep] using hOpenN
  have hWsB : ksWs.st.cur.bytes = tinyByteAt bs := by
    have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
      simpa [tinyContainerAdvance] using hbytes
    simpa [ksWs, tinyContainerSkipWs, tinySkipWsStep] using hOpenB
  have hCloseI : ksClose.st.cur.i = skipFrom bs (i + 1) + 1 := by
    dsimp only [ksClose]
    rw [tinyContainerAdvance_cursor, hWsI]
  have hCloseN : ksClose.st.cur.n = bs.length := by
    simpa [ksClose, tinyContainerAdvance] using hWsN
  have hCloseB : ksClose.st.cur.bytes = tinyByteAt bs := by
    simpa [ksClose, tinyContainerAdvance] using hWsB
  have hres := tinyArrayStep_empty_eq
    (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
    (ks := ks) (bs := bs) (i := i) hbytes hn hi hbracket hclosing
  have hfin : tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
      (.ok o, ksFin) := by
    rw [hstep]
    change tinyArrayStep tinySingletons dictEnv shippedTinyValueOps
      (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel) ks = _
    rw [hres]
    dsimp only [ksFin, ksL, o, ksClose, ksWs]
    simp only [tinyContainerEmptyResult, tinyContainerClearItems, shipped_newList_eq]
  refine ⟨o, ksFin, hfin, ?_, ?_, ?_, ?_⟩
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseI
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseN
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseB
  · unfold TinyValueDenotes
    refine ParserValueDenotes.array (S := tinySingletons) (m := Mem.empty)
      (st := tinyInvState ksFin.st.inv) (o := o) (ids := []) (vs := [])
      ?_ ParserValuesDenote.nil
    unfold CellIs tinyInvState
    obtain ⟨c, hlook, hobj⟩ := listInstall_fresh_empty_cell ksClose.st.inv
    refine ⟨c, ?_, hobj⟩
    simpa [ksFin, ksL, tinyContainerClearItems, o] using hlook

private theorem tinyValueFuel_object_empty
    (fuel : Nat) {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hn : ks.st.cur.n = bs.length)
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hi : ks.st.cur.i = i)
    (hbrace : bs[i]? = some 0x7B)
    (hclosing : bs[skipFrom bs (i + 1)]? = some 0x7D) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = skipFrom bs (i + 1) + 1 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.object []) := by
  have hstep := tinyValueFuel_dispatch_object (fuel := fuel) hn hbytes hi hbrace
  let ksWs := tinyContainerSkipWs (tinyContainerAdvance ks 1)
  let ksClose := tinyContainerAdvance ksWs 1
  let o := freshObjId ksClose.st.inv
  let ksL := { ksClose with st := { ksClose.st with
      inv := ksClose.st.inv.alloc o (.dict []),
      items := [] } }
  let ksFin := tinyContainerClearItems ksL
  have hWsI : ksWs.st.cur.i = skipFrom bs (i + 1) := by
    have hOpenI : (tinyContainerAdvance ks 1).st.cur.i = i + 1 := by
      rw [tinyContainerAdvance_cursor, hi]
    have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
      simpa [tinyContainerAdvance] using hn
    have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
      simpa [tinyContainerAdvance] using hbytes
    have hOpenPos : (tinyContainerAdvance ks 1).st.cur.i ≤
        (tinyContainerAdvance ks 1).st.cur.n := by
      rw [hOpenI, hOpenN]
      exact Nat.succ_le_of_lt (ByteString.getElem?_eq_some_iff.mp hbrace).1
    have h := tinyContainerSkipWs_cursor (ks := tinyContainerAdvance ks 1)
      hOpenB hOpenN hOpenPos
    simpa [ksWs, hOpenI] using h
  have hWsN : ksWs.st.cur.n = bs.length := by
    have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
      simpa [tinyContainerAdvance] using hn
    simpa [ksWs, tinyContainerSkipWs, tinySkipWsStep] using hOpenN
  have hWsB : ksWs.st.cur.bytes = tinyByteAt bs := by
    have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
      simpa [tinyContainerAdvance] using hbytes
    simpa [ksWs, tinyContainerSkipWs, tinySkipWsStep] using hOpenB
  have hCloseI : ksClose.st.cur.i = skipFrom bs (i + 1) + 1 := by
    dsimp only [ksClose]
    rw [tinyContainerAdvance_cursor, hWsI]
  have hCloseN : ksClose.st.cur.n = bs.length := by
    simpa [ksClose, tinyContainerAdvance] using hWsN
  have hCloseB : ksClose.st.cur.bytes = tinyByteAt bs := by
    simpa [ksClose, tinyContainerAdvance] using hWsB
  have hres := tinyObjectStep_empty_eq
    (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
    (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true)
    (ks := ks) (bs := bs) (i := i) hbytes hn hi hbrace hclosing
  have hfin : tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
      (.ok o, ksFin) := by
    rw [hstep]
    change tinyObjectStep tinySingletons dictEnv shippedTinyValueOps
      (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
      (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true) ks = _
    rw [hres]
    dsimp only [ksFin, ksL, o, ksClose, ksWs]
    simp only [tinyContainerEmptyResult, tinyContainerClearItems,
      shipped_newDict_empty_eq]
  refine ⟨o, ksFin, hfin, ?_, ?_, ?_, ?_⟩
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseI
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseN
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseB
  · unfold TinyValueDenotes
    refine ParserValueDenotes.object (S := tinySingletons) (m := Mem.empty)
      (st := tinyInvState ksFin.st.inv) (o := o) (entries := [])
      (ms := []) ?_ ?_
    · unfold CellIs tinyInvState
      obtain ⟨c, hlook, hobj⟩ := alloc_fresh_dict_cell ksClose.st.inv
      refine ⟨c, ?_, hobj⟩
      simpa [ksFin, ksL, tinyContainerClearItems, o] using hlook
    · simpa [dedupObjectMembers, upsertObjectMember] using
        (ParserObjectEntriesDenote.nil (S := tinySingletons) (m := Mem.empty)
          (st := tinyInvState ksFin.st.inv))

private theorem TinyElemsAt.start_lt_length {bs : Bytes} {i : Nat}
    {vs : List Value} {k : Nat} (h : TinyElemsAt bs i vs k) :
    i < bs.length := by
  cases h with
  | last hv _ => exact hv.lt_length
  | cons hv _ _ => exact hv.lt_length

private theorem TinyMembersAt.start_lt_length {bs : Bytes} {i : Nat}
    {ms : List (List Nat × Value)} {k : Nat}
    (h : TinyMembersAt bs i ms k) : i < bs.length := by
  cases h with
  | last hb _ _ _ _ => exact (ByteString.getElem?_eq_some_iff.mp hb).1
  | cons hb _ _ _ _ _ => exact (ByteString.getElem?_eq_some_iff.mp hb).1

private theorem TinyArrBodyAt.start_lt_length {bs : Bytes} {i : Nat}
    {vs : List Value} {j : Nat} (h : TinyArrBodyAt bs i vs j) :
    i < bs.length := by
  cases h with
  | empty hclose =>
      have h1 := (ByteString.getElem?_eq_some_iff.mp hclose).1
      have h2 := tinySkipFrom_ge bs i
      omega
  | elems he =>
      have h1 := TinyElemsAt.start_lt_length he
      have h2 := tinySkipFrom_ge bs i
      omega

private theorem TinyObjBodyAt.start_lt_length {bs : Bytes} {i : Nat}
    {ms : List (List Nat × Value)} {j : Nat}
    (h : TinyObjBodyAt bs i ms j) : i < bs.length := by
  cases h with
  | empty hclose =>
      have h1 := (ByteString.getElem?_eq_some_iff.mp hclose).1
      have h2 := tinySkipFrom_ge bs i
      omega
  | members hm =>
      have h1 := TinyMembersAt.start_lt_length hm
      have h2 := tinySkipFrom_ge bs i
      omega

private theorem TinyValueAt.start_ne_close {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat} (h : TinyValueAt bs i v j) :
    bs[i]? ≠ some 0x5D := by
  cases h with
  | literal hlit =>
      intro hb
      unfold tinyLiteral at hlit
      rw [hb] at hlit
      simp at hlit
  | string hq _ =>
      intro hb
      rw [hq] at hb
      injection hb with hEq
      exact absurd hEq (by decide)
  | number hstart _ =>
      intro hb
      rcases hstart with h | ⟨b, h', hdig⟩
      · rw [h] at hb
        injection hb with hEq
        exact absurd hEq (by decide)
      · rw [h'] at hb
        injection hb with hEq
        subst hEq
        exact absurd hdig (by decide)
  | array hb _ =>
      intro h5d
      rw [hb] at h5d
      injection h5d with hEq
      exact absurd hEq (by decide)
  | object hb _ =>
      intro h5d
      rw [hb] at h5d
      injection h5d with hEq
      exact absurd hEq (by decide)

private theorem TinyElemsAt.start_ne_close {bs : Bytes} {i : Nat}
    {vs : List Value} {k : Nat} (h : TinyElemsAt bs i vs k) :
    bs[i]? ≠ some 0x5D := by
  cases h with
  | last hv _ => exact TinyValueAt.start_ne_close hv
  | cons hv _ _ => exact TinyValueAt.start_ne_close hv

private theorem TinyValueAt.start_ne_brace {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat} (h : TinyValueAt bs i v j) :
    bs[i]? ≠ some 0x7D := by
  cases h with
  | literal hlit =>
      intro hb
      unfold tinyLiteral at hlit
      rw [hb] at hlit
      simp at hlit
  | string hq _ =>
      intro hb
      rw [hq] at hb
      injection hb with hEq
      exact absurd hEq (by decide)
  | number hstart _ =>
      intro hb
      rcases hstart with h | ⟨b, h', hdig⟩
      · rw [h] at hb
        injection hb with hEq
        exact absurd hEq (by decide)
      · rw [h'] at hb
        injection hb with hEq
        subst hEq
        exact absurd hdig (by decide)
  | array hb _ =>
      intro h7d
      rw [hb] at h7d
      injection h7d with hEq
      exact absurd hEq (by decide)
  | object hb _ =>
      intro h7d
      rw [hb] at h7d
      injection h7d with hEq
      exact absurd hEq (by decide)

private theorem tinyAt_bounds_pack (bs : Bytes) :
    ∀ n : Nat, ∀ i : Nat, bs.length - i ≤ n →
      (∀ (v : Value) (j : Nat), TinyValueAt bs i v j → i < j) ∧
      (∀ (vs : List Value) (k : Nat), TinyElemsAt bs i vs k → i < k) ∧
      (∀ (ms : List (List Nat × Value)) (k : Nat),
        TinyMembersAt bs i ms k → i < k) ∧
      (∀ (vs : List Value) (j : Nat), TinyArrBodyAt bs i vs j → i < j) ∧
      (∀ (ms : List (List Nat × Value)) (j : Nat),
        TinyObjBodyAt bs i ms j → i < j) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro i hi
      have ihAt : ∀ i' : Nat, i < i' → i' < bs.length →
          (∀ (v : Value) (j : Nat), TinyValueAt bs i' v j → i' < j) ∧
          (∀ (vs : List Value) (k : Nat), TinyElemsAt bs i' vs k → i' < k) ∧
          (∀ (ms : List (List Nat × Value)) (k : Nat),
            TinyMembersAt bs i' ms k → i' < k) ∧
          (∀ (vs : List Value) (j : Nat), TinyArrBodyAt bs i' vs j → i' < j) ∧
          (∀ (ms : List (List Nat × Value)) (j : Nat),
            TinyObjBodyAt bs i' ms j → i' < j) := by
        intro i' hlt hi'Lt
        have hlen : bs.length - i' < n := by omega
        exact ih (bs.length - i') hlen i' (Nat.le_refl _)
      have valueAtHere : ∀ (v : Value) (j : Nat),
          TinyValueAt bs i v j → i < j := by
        intro v j hv
        cases hv with
        | literal hlit =>
            cases hb : bs[i]? with
            | none =>
                unfold tinyLiteral at hlit
                rw [hb] at hlit
                simp at hlit
            | some c =>
                by_cases h74 : c = 0x74
                · subst h74
                  have hlit' : tinyLit bs i [0x74, 0x72, 0x75, 0x65]
                      (.bool true) = some (v, j) := by
                    simpa [tinyLiteral, hb] using hlit
                  obtain ⟨-, -, hj⟩ := tinyLit_spec hlit'
                  rw [hj]
                  simp
                · by_cases h66 : c = 0x66
                  · subst h66
                    have hlit' : tinyLit bs i [0x66, 0x61, 0x6C, 0x73, 0x65]
                        (.bool false) = some (v, j) := by
                      simpa [tinyLiteral, hb, h74] using hlit
                    obtain ⟨-, -, hj⟩ := tinyLit_spec hlit'
                    rw [hj]
                    simp
                  · by_cases h6e : c = 0x6E
                    · subst h6e
                      have hlit' : tinyLit bs i [0x6E, 0x75, 0x6C, 0x6C]
                          .null = some (v, j) := by
                        simpa [tinyLiteral, hb, h74, h66] using hlit
                      obtain ⟨-, -, hj⟩ := tinyLit_spec hlit'
                      rw [hj]
                      simp
                    · exfalso
                      have hbad := hlit
                      simp [tinyLiteral, hb, h74, h66, h6e] at hbad
        | string hq hstr =>
            obtain ⟨cs, -, -, hadv⟩ := tinyString_sound hq hstr
            exact hadv
        | number hstart hnum =>
            obtain ⟨lex, -, -, hadv⟩ := tinyNumber_sound hnum
            exact hadv
        | array hb hbody =>
            have hstart := TinyArrBodyAt.start_lt_length hbody
            have hlt : i < i + 1 := by omega
            have hbnd := (ihAt (i + 1) hlt hstart).2.2.2.1 _ _ hbody
            omega
        | object hb hbody =>
            have hstart := TinyObjBodyAt.start_lt_length hbody
            have hlt : i < i + 1 := by omega
            have hbnd := (ihAt (i + 1) hlt hstart).2.2.2.2 _ _ hbody
            omega
      have elemsHere : ∀ (vs : List Value) (k : Nat),
          TinyElemsAt bs i vs k → i < k := by
        intro vs k he
        cases he with
        | @last _ v j hv hclose =>
            have hij := valueAtHere _ _ hv
            have hge := tinySkipFrom_ge bs j
            omega
        | @cons _ v j vs k hv hcomma htail =>
            have hij := valueAtHere _ _ hv
            let nex := skipFrom bs (skipFrom bs j + 1)
            have hnex_gt : i < nex := by
              have hg1 := tinySkipFrom_ge bs j
              have hg2 := tinySkipFrom_ge bs (skipFrom bs j + 1)
              omega
            have hstartLt := TinyElemsAt.start_lt_length htail
            have htailLt := (ihAt nex hnex_gt hstartLt).2.1 _ _ htail
            omega
      have membersHere : ∀ (ms : List (List Nat × Value)) (k : Nat),
          TinyMembersAt bs i ms k → i < k := by
        intro ms k hm
        cases hm with
        | @last _ cs nk v nv hb hk hcol hv hclose =>
            obtain ⟨_, -, -, hadv⟩ := tinyString_sound hb hk
            have hnk_ge := tinySkipFrom_ge bs nk
            have hnv := tinySkipFrom_ge bs nv
            have hstart := hv.lt_length
            have hk_gt : i < skipFrom bs (skipFrom bs nk + 1) := by
              have h1 := tinySkipFrom_ge bs (skipFrom bs nk + 1)
              omega
            have hvlt : skipFrom bs (skipFrom bs nk + 1) < nv :=
              (ihAt _ hk_gt hstart).1 _ _ hv
            have hclosege := tinySkipFrom_ge bs nv
            omega
        | @cons _ cs nk v nv ms k hb hk hcol hv hcomma htail =>
            obtain ⟨_, -, -, hadv⟩ := tinyString_sound hb hk
            have hnk_ge := tinySkipFrom_ge bs nk
            have hvstart_gt : i < skipFrom bs (skipFrom bs nk + 1) := by
              have h1 := tinySkipFrom_ge bs (skipFrom bs nk + 1)
              omega
            have hvlt := (ihAt _ hvstart_gt hv.lt_length).1 _ _ hv
            have hvend_gt : i < nv := by
              have hnv := tinySkipFrom_ge bs nv
              omega
            let nex := skipFrom bs (skipFrom bs nv + 1)
            have hnex_gt : i < nex := by
              have h1 := tinySkipFrom_ge bs nv
              have h2 := tinySkipFrom_ge bs (skipFrom bs nv + 1)
              omega
            have hstartLt := TinyMembersAt.start_lt_length htail
            have htailLt := (ihAt nex hnex_gt hstartLt).2.2.1 _ _ htail
            omega
      have arrBodyHere : ∀ (vs : List Value) (j : Nat),
          TinyArrBodyAt bs i vs j → i < j := by
        intro vs j hb
        cases hb with
        | empty hclose =>
            have hge := tinySkipFrom_ge bs i
            have hLt := (ByteString.getElem?_eq_some_iff.mp hclose).1
            omega
        | @elems _ vs k he =>
            let st := skipFrom bs i
            have hst_ge : i ≤ st := tinySkipFrom_ge bs i
            by_cases hst : st = i
            · have he' : TinyElemsAt bs i vs k := by
                simpa [st, hst] using he
              have hlt := elemsHere _ _ he'
              omega
            · have hst_gt : i < st := by omega
              have hstart := TinyElemsAt.start_lt_length he
              have heLt := (ihAt st hst_gt hstart).2.1 _ _ he
              omega
      have objBodyHere : ∀ (ms : List (List Nat × Value)) (j : Nat),
          TinyObjBodyAt bs i ms j → i < j := by
        intro ms j hb
        cases hb with
        | empty hclose =>
            have hge := tinySkipFrom_ge bs i
            have hLt := (ByteString.getElem?_eq_some_iff.mp hclose).1
            omega
        | @members _ ms k hm =>
            let st := skipFrom bs i
            have hst_ge : i ≤ st := tinySkipFrom_ge bs i
            by_cases hst : st = i
            · have hm' : TinyMembersAt bs i ms k := by
                simpa [st, hst] using hm
              have hlt := membersHere _ _ hm'
              omega
            · have hst_gt : i < st := by omega
              have hstart := TinyMembersAt.start_lt_length hm
              have hmLt := (ihAt st hst_gt hstart).2.2.1 _ _ hm
              omega
      exact ⟨valueAtHere, elemsHere, membersHere, arrBodyHere, objBodyHere⟩

private theorem TinyValueAt.lt_end {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat} (h : TinyValueAt bs i v j) : i < j :=
  (tinyAt_bounds_pack bs (bs.length - i) i (Nat.le_refl _)).1 v j h

/-- The empty-array case of `TinyArrayBranch`: an accepted empty array body
constructs the fresh list object at the closing-bracket successor. -/
theorem tinyValueFuel_array_empty_branch (fuel : Nat) :
    ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat} {j : Nat},
      TinyKeyInvariant tinySingletons m0 ks →
      ks.st.items = [] →
      ks.st.inv.err = none →
      ks.st.cur.n = bs.length →
      ks.st.cur.bytes = tinyByteAt bs →
      ks.st.cur.i = i →
      bs.length ≤ tinyBoundBytes →
      fuel + i ≥ bs.length →
      bs[i]? = some 0x5B →
      TinyArrBodyAt bs (i + 1) [] j →
      ∃ (o : ObjId) (ks' : TinyKeyClientState),
        tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
          (.ok o, ks') ∧
        ks'.st.cur.i = j ∧
        ks'.st.cur.n = bs.length ∧
        ks'.st.cur.bytes = tinyByteAt bs ∧
        TinyValueDenotes tinySingletons ks'.st.inv o (.array []) := by
  intro m0 ks bs i j hinv hitems herr hn hbytes hi hbound hprev hbracket hbody
  cases hbody with
  | empty hclosing =>
      obtain ⟨o, ks', hrun, hcur, hn', hbytes', hden⟩ :=
        tinyValueFuel_array_empty fuel hn hbytes hi hbracket hclosing
      exact ⟨o, ks', hrun, hcur, hn', hbytes', hden⟩
  | elems he => cases he

/-- The empty-object case of `TinyObjectBranch`: an accepted empty object body
constructs the fresh dict object at the closing-brace successor. -/
theorem tinyValueFuel_object_empty_branch (fuel : Nat) :
    ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat} {j : Nat},
      TinyKeyInvariant tinySingletons m0 ks →
      ks.st.items = [] →
      ks.st.inv.err = none →
      ks.st.cur.n = bs.length →
      ks.st.cur.bytes = tinyByteAt bs →
      ks.st.cur.i = i →
      bs.length ≤ tinyBoundBytes →
      fuel + i ≥ bs.length →
      bs[i]? = some 0x7B →
      TinyObjBodyAt bs (i + 1) [] j →
      ∃ (o : ObjId) (ks' : TinyKeyClientState),
        tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
          (.ok o, ks') ∧
        ks'.st.cur.i = j ∧
        ks'.st.cur.n = bs.length ∧
        ks'.st.cur.bytes = tinyByteAt bs ∧
        TinyValueDenotes tinySingletons ks'.st.inv o (.object []) := by
  intro m0 ks bs i j hinv hitems herr hn hbytes hi hbound hprev hbrace hbody
  cases hbody with
  | empty hclosing =>
      obtain ⟨o, ks', hrun, hcur, hn', hbytes', hden⟩ :=
        tinyValueFuel_object_empty fuel hn hbytes hi hbrace hclosing
      exact ⟨o, ks', hrun, hcur, hn', hbytes', hden⟩
  | members hm => cases hm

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

/-- Concrete source witness for the discharged empty-array case: the shipped
`Tiny.value` on `[]` constructs a list object whose denotation is `.array []`
at cursor `2`. -/
theorem witness_tinyValueFuel_empty_array :
    let bytes : List UInt8 := [0x5B, 0x5D]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 2 ∧ ks'.st.cur.n = 2 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.array []) := by
  dsimp only
  let bytes : List UInt8 := [0x5B, 0x5D]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 2 := by decide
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
  have hblen : b.length = 2 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hbracket : b[0]? = some 0x5B := by decide +kernel
  have hbody : TinyArrBodyAt b 1 [] 2 := by
    have hs : skipFrom b 1 = 1 := by decide +kernel
    have hclose : b[skipFrom b 1]? = some 0x5D := by
      rw [hs]
      decide +kernel
    have h := TinyArrBodyAt.empty (bs := b) (i := 1) hclose
    simpa [hs] using h
  obtain ⟨o, ks', hrun, hci, hcn, -, hden⟩ :=
    tinyValueFuel_array_empty_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (j := 2) hkey hitems herr hksn hbytes hksi hbound
      (by omega) hbracket hbody
  refine ⟨o, ks', hrun, ?_, ?_, hden⟩
  · rw [hci]
  · rw [hcn, hblen]

/-- Concrete source witness for the discharged empty-object case: the shipped
`Tiny.value` on `{}` constructs a dict object whose denotation is
`.object []` at cursor `2`. -/
theorem witness_tinyValueFuel_empty_object :
    let bytes : List UInt8 := [0x7B, 0x7D]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 2 ∧ ks'.st.cur.n = 2 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.object []) := by
  dsimp only
  let bytes : List UInt8 := [0x7B, 0x7D]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 2 := by decide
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
  have hblen : b.length = 2 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hbrace : b[0]? = some 0x7B := by decide +kernel
  have hbody : TinyObjBodyAt b 1 [] 2 := by
    have hs : skipFrom b 1 = 1 := by decide +kernel
    have hclose : b[skipFrom b 1]? = some 0x7D := by
      rw [hs]
      decide +kernel
    have h := TinyObjBodyAt.empty (bs := b) (i := 1) hclose
    simpa [hs] using h
  obtain ⟨o, ks', hrun, hci, hcn, -, hden⟩ :=
    tinyValueFuel_object_empty_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (j := 2) hkey hitems herr hksn hbytes hksi hbound
      (by omega) hbrace hbody
  refine ⟨o, ks', hrun, ?_, ?_, hden⟩
  · rw [hci]
  · rw [hcn, hblen]

private theorem tinyByteAt_eq_of_drop_cons {bs : Bytes} {i : Nat} {b : UInt8}
    {rest : Bytes} (h : bs.drop i = b +: rest) :
    tinyByteAt bs i = b := by
  have hhead : bs[i]? = some b := by
    rw [← ByteString.head?_drop, h, ByteString.head?_cons]
  simp [tinyByteAt, hhead]

private theorem tinyByteAt_eq_of_drop_drop_cons {bs : Bytes} {i n : Nat}
    {b : UInt8} {rest : Bytes} (h : (bs.drop i).drop n = b +: rest) :
    tinyByteAt bs (i + n) = b := by
  have hhead : ((bs.drop i).drop n).head? = some b := by
    rw [h]
    rfl
  have hsome : (bs.drop i)[n]? = some b := by
    rw [← ByteString.head?_drop (bs.drop i) n]
    exact hhead
  have hsome' : bs[i + n]? = some b := by
    rw [← ByteString.getElem?_drop bs i n]
    exact hsome
  unfold tinyByteAt
  rw [hsome']
  simp

private theorem drop_length_eq {b r : Bytes} {k w : Nat}
    (hk : b.drop k = r) (hle : k ≤ b.length) (hlen : b.length = r.length + w) :
    k = w := by
  have h1 : (b.drop k).length = r.length := by rw [hk]
  rw [ByteString.length_drop] at h1
  omega

private theorem land_C0_eq_80 (n : Nat) (hlo : 0x80 ≤ n) (hhi : n ≤ 0xBF) :
    Nat.land n 0xC0 = 0x80 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.land_eq, Nat.testBit_and]
  have hd7 : decide (7 = i) = decide (i = 7) := by simp [eq_comm]
  have hd6 : decide (6 = i) = decide (i = 6) := by simp [eq_comm]
  have h128 : (0x80 : Nat).testBit i = decide (i = 7) := by
    rw [show (0x80 : Nat) = 2 ^ 7 by decide, Nat.testBit_two_pow, hd7]
  have hC0 : (0xC0 : Nat).testBit i = (decide (i = 7) || decide (i = 6)) := by
    rw [show (0xC0 : Nat) = 2 ^ 7 ||| 2 ^ 6 by decide, Nat.testBit_or,
      Nat.testBit_two_pow, Nat.testBit_two_pow, hd7, hd6]
  rw [h128, hC0]
  by_cases hi7 : i = 7
  · subst i
    have h7n : n.testBit 7 = true := by
      apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i := 7)
      · omega
      · omega
    simp [h7n]
  · by_cases hi6 : i = 6
    · subst i
      have h6n : n.testBit 6 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : n / 2 ^ 6 = 2 := by
          rw [show (2 : Nat) ^ 6 = 64 by decide]
          omega
        simp [hdiv]
      simp [h6n]
    · simp [hi7, hi6]

private theorem utf8SeqCpStepNat_two (get : Nat → UInt8) (b0 b1 : UInt8)
    (g0 : get 0 = b0) (g1 : get 1 = b1)
    (h0 : 0xC2 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xDF)
    (h1 : 0x80 ≤ b1.toNat) (h1' : b1.toNat ≤ 0xBF) :
    utf8SeqCpStepNat get =
      (b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80) := by
  have hlt80 : ¬ (b0 < 0x80) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  have hltE0 : b0 < 0xE0 := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  unfold utf8SeqCpStepNat
  simp [g0, g1, hlt80, hltE0]
  rw [Nat.and_two_pow_sub_one_eq_mod b0.toNat 5,
      Nat.and_two_pow_sub_one_eq_mod b1.toNat 6]
  have hm0 : 2 ^ 5 = (32 : Nat) := by decide
  have hm1 : 2 ^ 6 = (64 : Nat) := by decide
  rw [hm0, hm1]
  have hb0mod : b0.toNat % 32 = b0.toNat - 192 := by omega
  have hb1mod : b1.toNat % 64 = b1.toNat - 128 := by omega
  rw [hb0mod, hb1mod]
  have hb : b1.toNat - 128 < 2 ^ 6 := by show b1.toNat - 128 < 64; omega
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := b1.toNat - 128)
    (a := b0.toNat - 192) hb]
  simp [Nat.shiftLeft_eq]

private theorem utf8SeqCpStepNat_three (get : Nat → UInt8) (b0 b1 b2 : UInt8)
    (g0 : get 0 = b0) (g1 : get 1 = b1) (g2 : get 2 = b2)
    (h0 : 0xE0 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xEF)
    (h1 : 0x80 ≤ b1.toNat) (h1' : b1.toNat ≤ 0xBF)
    (h2 : 0x80 ≤ b2.toNat) (h2' : b2.toNat ≤ 0xBF) :
    utf8SeqCpStepNat get =
      (b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by
  have hlt80 : ¬ (b0 < 0x80) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  have hltE0 : ¬ (b0 < 0xE0) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  have hltF0 : b0 < 0xF0 := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  unfold utf8SeqCpStepNat
  simp [g0, g1, g2, hlt80, hltE0, hltF0]
  rw [Nat.and_two_pow_sub_one_eq_mod b0.toNat 4,
      Nat.and_two_pow_sub_one_eq_mod b1.toNat 6,
      Nat.and_two_pow_sub_one_eq_mod b2.toNat 6]
  have hm0 : 2 ^ 4 = (16 : Nat) := by decide
  have hm1 : 2 ^ 6 = (64 : Nat) := by decide
  rw [hm0, hm1]
  have ha : b0.toNat % 16 = b0.toNat - 0xE0 := by omega
  have hb : b1.toNat % 64 = b1.toNat - 0x80 := by omega
  have hc : b2.toNat % 64 = b2.toNat - 0x80 := by omega
  rw [ha, hb, hc]
  have hb_lt : b1.toNat - 0x80 < 2 ^ 6 := by show b1.toNat - 128 < 64; omega
  have hc_lt : b2.toNat - 0x80 < 2 ^ 6 := by show b2.toNat - 128 < 64; omega
  have hinner : (b0.toNat - 0xE0) <<< 12 ||| (b1.toNat - 0x80) <<< 6 =
      (((b0.toNat - 0xE0) <<< 6) + (b1.toNat - 0x80)) <<< 6 := by
    rw [show (b0.toNat - 0xE0) <<< 12 = ((b0.toNat - 0xE0) <<< 6) <<< 6 by
      simp [Nat.shiftLeft_eq, Nat.mul_assoc]]
    rw [← Nat.shiftLeft_or_distrib]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := b1.toNat - 0x80)
      (a := (b0.toNat - 0xE0)) hb_lt]
  rw [hinner]
  have houter : ((((b0.toNat - 0xE0) <<< 6) + (b1.toNat - 0x80)) <<< 6 |||
      (b2.toNat - 0x80)) =
      ((((b0.toNat - 0xE0) <<< 6) + (b1.toNat - 0x80)) <<< 6) + (b2.toNat - 0x80) := by
    exact (Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := b2.toNat - 0x80)
      (a := ((b0.toNat - 0xE0) <<< 6) + (b1.toNat - 0x80)) hc_lt).symm
  rw [houter]
  simp [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]

private theorem utf8SeqCpStepNat_four (get : Nat → UInt8) (b0 b1 b2 b3 : UInt8)
    (g0 : get 0 = b0) (g1 : get 1 = b1) (g2 : get 2 = b2) (g3 : get 3 = b3)
    (h0 : 0xF0 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xF4)
    (h1 : 0x80 ≤ b1.toNat) (h1' : b1.toNat ≤ 0xBF)
    (h2 : 0x80 ≤ b2.toNat) (h2' : b2.toNat ≤ 0xBF)
    (h3 : 0x80 ≤ b3.toNat) (h3' : b3.toNat ≤ 0xBF) :
    utf8SeqCpStepNat get =
      (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
        (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by
  have hlt80 : ¬ (b0 < 0x80) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  have hltE0 : ¬ (b0 < 0xE0) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  have hltF0 : ¬ (b0 < 0xF0) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  unfold utf8SeqCpStepNat
  simp [g0, g1, g2, g3, hlt80, hltE0, hltF0]
  rw [Nat.and_two_pow_sub_one_eq_mod b0.toNat 3,
      Nat.and_two_pow_sub_one_eq_mod b1.toNat 6,
      Nat.and_two_pow_sub_one_eq_mod b2.toNat 6,
      Nat.and_two_pow_sub_one_eq_mod b3.toNat 6]
  have hm0 : 2 ^ 3 = (8 : Nat) := by decide
  have hm1 : 2 ^ 6 = (64 : Nat) := by decide
  rw [hm0, hm1]
  have ha : b0.toNat % 8 = b0.toNat - 0xF0 := by omega
  have hb : b1.toNat % 64 = b1.toNat - 0x80 := by omega
  have hc : b2.toNat % 64 = b2.toNat - 0x80 := by omega
  have hd : b3.toNat % 64 = b3.toNat - 0x80 := by omega
  rw [ha, hb, hc, hd]
  generalize hga : b0.toNat - 0xF0 = a
  generalize hgb : b1.toNat - 0x80 = b
  generalize hgc : b2.toNat - 0x80 = c
  generalize hgd : b3.toNat - 0x80 = d
  have hb_lt : b < 2 ^ 6 := by
    rw [← hgb]; show b1.toNat - 128 < 64; omega
  have hc_lt : c < 2 ^ 6 := by
    rw [← hgc]; show b2.toNat - 128 < 64; omega
  have hd_lt : d < 2 ^ 6 := by
    rw [← hgd]; show b3.toNat - 128 < 64; omega
  have hstep1 : a <<< 18 ||| b <<< 12 = ((a <<< 6) + b) <<< 12 := by
    rw [show a <<< 18 = (a <<< 6) <<< 12 by simp [Nat.shiftLeft_eq, Nat.mul_assoc]]
    rw [← Nat.shiftLeft_or_distrib]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := b) (a := a) hb_lt]
  rw [hstep1]
  have hstep2 : (((a <<< 6) + b) <<< 12 ||| c <<< 6) =
      (((((a <<< 6) + b) <<< 6) + c) <<< 6) := by
    rw [show ((a <<< 6) + b) <<< 12 = ((((a <<< 6) + b) <<< 6) <<< 6) by
      simp [Nat.shiftLeft_eq, Nat.mul_assoc]]
    rw [← Nat.shiftLeft_or_distrib]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := c)
      (a := ((a <<< 6) + b)) hc_lt]
  rw [hstep2]
  have hstep3 : (((((a <<< 6) + b) <<< 6) + c) <<< 6 ||| d) =
      (((((a <<< 6) + b) <<< 6) + c) <<< 6) + d := by
    exact (Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := d)
      (a := (((a <<< 6) + b) <<< 6) + c) hd_lt).symm
  rw [hstep3]
  rw [← hga, ← hgb, ← hgc, ← hgd]
  simp [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]

/-- Model strict `utf8Step` success yields both source step denotations. -/
theorem tiny_utf8Denote_of_utf8Step {bs : Bytes} {i stop cp k : Nat}
    (h : utf8Step bs i stop = some (cp, k)) :
    utf8StepDenote (tinyByteAt bs) i stop = (cp, k) ∧
      utf8StepStrictDenote (tinyByteAt bs) i stop = some (cp, k) := by
  obtain ⟨hstop, hkne, hchar, hlen⟩ := utf8Step_forward h
  let get := tinyByteAt bs
  change utf8StepDenote get i stop = (cp, k) ∧
    utf8StepStrictDenote get i stop = some (cp, k)
  generalize hb : bs.drop i = b at hchar
  generalize hk3 : b.drop k = r at hchar
  have hk_le : k ≤ b.length := by
    rw [← hb, ByteString.length_drop]
    omega
  have hpin : ∀ w : Nat, b.length = r.length + w → k = w :=
    fun w hlen' => drop_length_eq hk3 hk_le hlen'
  cases hchar with
  | @one b0 rest hlt =>
      have hkw : k = 1 := by
        apply hpin
        rw [ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = b0 := tinyByteAt_eq_of_drop_cons hb
      have hstop1 : i + 1 ≤ stop := hstop
      have hnotge : ¬ i ≥ stop := by omega
      constructor
      · have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
          rw [hb0]
          simp [utf8SeqLenStepNat, hlt]
          omega
        unfold utf8StepDenote
        rw [if_neg hnc]
        simp [get, hb0, utf8SeqLenStepNat, hlt, utf8SeqCpStepNat]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hlt]
  | @two b0 b1 rest h0 h0' h1 h1' =>
      have hkw : k = 2 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = b0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := r) (by rw [hb]; simp)
      have h0n : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0'
        exact ⟨h0, h0'⟩
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have hnot80 : ¬ (b0 < 0x80) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 2 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80) := by
        exact utf8SeqCpStepNat_two (fun r => get (i + r)) b0 b1
          (by simpa using hb0) (by simpa using hb1)
          h0n.1 h0n.2 h1n.1 h1n.2
      have hltE0 : b0 < 0xE0 := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        have hlen2 : utf8SeqLenStepNat b0 = 2 := by
          unfold utf8SeqLenStepNat
          rw [if_neg hnot80, if_pos hltE0]
        rw [hb0, hlen2]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc]
        simp [get, hb0, hnc, utf8SeqLenStepNat, hnot80, hltE0, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hnot80, h0, h0', h1, h1', hnottail,
          hlo_ok, hhi_ok, hcp]
  | @three₀ b1 b2 rest h1 h1' h2 h2' =>
      have hkw : k = 3 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = 0xE0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := r) (by rw [hb]; rfl)
      have h1n : 0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have hnot80 : ¬ ((0xE0 : UInt8) < 0x80) := by decide
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 3 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0xA0) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by
        have h := utf8SeqCpStepNat_three (fun r => get (i + r)) 0xE0 b1 b2
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by decide) (by decide) (by omega : 0x80 ≤ b1.toNat) h1n.2
          h2n.1 h2n.2
        simpa using h
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0]
        have hlen3 : utf8SeqLenStepNat (0xE0 : UInt8) = 3 := by decide
        rw [hlen3]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc]
        simp [get, hb0, hnc, utf8SeqLenStepNat, hnot80, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hnot80, h1, h1', h2, h2', hnottail,
          hlo_ok, hhi_ok, hcont2, hcp]
  | @three₁ b0 b1 b2 rest h0 h0' h1 h1' h2 h2' =>
      have hkw : k = 3 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = b0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := r) (by rw [hb]; rfl)
      have h0n : 0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEC := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0'
        exact ⟨h0, h0'⟩
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have hnot80 : ¬ (b0 < 0x80) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hnot2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
        intro hh
        have hle := UInt8.le_iff_toNat_le.mp hh.2
        simp at hle; omega
      have hnotE0 : ¬ b0 = 0xE0 := by
        intro hh
        have hE : b0.toNat = 0xE0 := by rw [hh]; decide
        omega
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 3 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b0.toNat - 0xE0) * 0x1000 +
            (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by
        exact utf8SeqCpStepNat_three (fun r => get (i + r)) b0 b1 b2
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by omega) (by omega) h1n.1 h1n.2 h2n.1 h2n.2
      have hltE0 : ¬ (b0 < 0xE0) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hltF0 : b0 < 0xF0 := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hlen3 : utf8SeqLenStepNat b0 = 3 := by
        unfold utf8SeqLenStepNat
        rw [if_neg hnot80, if_neg hltE0, if_pos hltF0]
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen3]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen3, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hnot80, hnot2, hnotE0, h0, h0',
          h1, h1', h2, h2', hnottail, hlo_ok, hhi_ok, hcont2, hcp]
  | @three₂ b1 b2 rest h1 h1' h2 h2' =>
      have hkw : k = 3 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = 0xED := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := r) (by rw [hb]; rfl)
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 3 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0x9F < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by
        have h := utf8SeqCpStepNat_three (fun r => get (i + r)) 0xED b1 b2
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by decide) (by decide) h1n.1 (by omega : b1.toNat ≤ 0xBF)
          h2n.1 h2n.2
        simpa using h
      have hlen3 : utf8SeqLenStepNat (0xED : UInt8) = 3 := by decide
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen3]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen3, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, h1, h1', h2, h2', hnottail,
          hlo_ok, hhi_ok, hcont2, hcp]
  | @three₃ b0 b1 b2 rest h0 h0' h1 h1' h2 h2' =>
      have hkw : k = 3 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = b0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := r) (by rw [hb]; rfl)
      have h0n : 0xEE ≤ b0.toNat ∧ b0.toNat ≤ 0xEF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0'
        exact ⟨h0, h0'⟩
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have hnot80 : ¬ (b0 < 0x80) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hnot2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
        intro hh
        have hle := UInt8.le_iff_toNat_le.mp hh.2
        simp at hle; omega
      have hnotE0 : ¬ b0 = 0xE0 := by
        intro hh
        have hE : b0.toNat = 0xE0 := by rw [hh]; decide
        omega
      have hnotE1EC : ¬ (0xE1 ≤ b0 ∧ b0 ≤ 0xEC) := by
        intro hh
        have hle : b0.toNat ≤ 0xEC := by
          simpa using UInt8.le_iff_toNat_le.mp hh.2
        omega
      have hnotED : ¬ b0 = 0xED := by
        intro hh
        have hE : b0.toNat = 0xED := by rw [hh]; decide
        omega
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 3 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b0.toNat - 0xE0) * 0x1000 +
            (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by
        exact utf8SeqCpStepNat_three (fun r => get (i + r)) b0 b1 b2
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by omega) (by omega) h1n.1 h1n.2 h2n.1 h2n.2
      have hltE0 : ¬ (b0 < 0xE0) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hltF0 : b0 < 0xF0 := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hlen3 : utf8SeqLenStepNat b0 = 3 := by
        unfold utf8SeqLenStepNat
        rw [if_neg hnot80, if_neg hltE0, if_pos hltF0]
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen3]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen3, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hnot80, hnot2, hnotE0, hnotE1EC,
          hnotED, h0, h0', h1, h1', h2, h2', hnottail, hlo_ok, hhi_ok,
          hcont2, hcp]
  | @four₀ b1 b2 b3 rest h1 h1' h2 h2' h3 h3' =>
      have hkw : k = 4 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = 0xF0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: b3 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := b3 +: r) (by rw [hb]; rfl)
      have hb3 : get (i + 3) = b3 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 3)
          (b := b3) (rest := r) (by rw [hb]; rfl)
      have h1n : 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have h3n : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h3 h3'
        exact ⟨h3, h3'⟩
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 4 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x90) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcont3 : b3.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b3.toNat h3n.1 h3n.2
      have hcontAll : ∀ x, x < 2 →
          (get (i + 2 + x)).toNat &&& 0xC0 = 0x80 := by
        intro x hx
        have hx01 : x = 0 ∨ x = 1 := by omega
        rcases hx01 with rfl | rfl
        · simpa [hb2] using hcont2
        · have hi3 : i + 2 + 1 = i + 3 := by omega
          rw [hi3]
          simpa [hb3] using hcont3
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
            (b3.toNat - 0x80) := by
        have h := utf8SeqCpStepNat_four (fun r => get (i + r)) 0xF0 b1 b2 b3
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by simpa using hb3) (by decide) (by decide)
          (by omega : 0x80 ≤ b1.toNat) h1n.2 h2n.1 h2n.2 h3n.1 h3n.2
        simpa using h
      have hlen4 : utf8SeqLenStepNat (0xF0 : UInt8) = 4 := by decide
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen4]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen4, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hb3, h1, h1', h2, h2', h3, h3',
          hnottail, hlo_ok, hhi_ok, hcont2, hcont3, hcontAll, hcp]
        exact hcontAll
  | @four₁ b0 b1 b2 b3 rest h0 h0' h1 h1' h2 h2' h3 h3' =>
      have hkw : k = 4 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = b0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: b3 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := b3 +: r) (by rw [hb]; rfl)
      have hb3 : get (i + 3) = b3 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 3)
          (b := b3) (rest := r) (by rw [hb]; rfl)
      have h0n : 0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3 := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0'
        exact ⟨h0, h0'⟩
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have h3n : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h3 h3'
        exact ⟨h3, h3'⟩
      have hnot80 : ¬ (b0 < 0x80) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hnot2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
        intro hh
        have hle : b0.toNat ≤ 0xDF := by
          simpa using UInt8.le_iff_toNat_le.mp hh.2
        omega
      have hnotE0 : ¬ b0 = 0xE0 := by
        intro hh
        have hE : b0.toNat = 0xE0 := by rw [hh]; decide
        omega
      have hnotE1EC : ¬ (0xE1 ≤ b0 ∧ b0 ≤ 0xEC) := by
        intro hh
        have hle : b0.toNat ≤ 0xEC := by
          simpa using UInt8.le_iff_toNat_le.mp hh.2
        omega
      have hnotED : ¬ b0 = 0xED := by
        intro hh
        have hE : b0.toNat = 0xED := by rw [hh]; decide
        omega
      have hnotEEEF : ¬ (0xEE ≤ b0 ∧ b0 ≤ 0xEF) := by
        intro hh
        have hle : b0.toNat ≤ 0xEF := by
          simpa using UInt8.le_iff_toNat_le.mp hh.2
        omega
      have hnotF0 : ¬ b0 = 0xF0 := by
        intro hh
        have hE : b0.toNat = 0xF0 := by rw [hh]; decide
        omega
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 4 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcont3 : b3.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b3.toNat h3n.1 h3n.2
      have hcontAll : ∀ x, x < 2 →
          (get (i + 2 + x)).toNat &&& 0xC0 = 0x80 := by
        intro x hx
        have hx01 : x = 0 ∨ x = 1 := by omega
        rcases hx01 with rfl | rfl
        · simpa [hb2] using hcont2
        · have hi3 : i + 2 + 1 = i + 3 := by omega
          rw [hi3]
          simpa [hb3] using hcont3
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
            (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by
        exact utf8SeqCpStepNat_four (fun r => get (i + r)) b0 b1 b2 b3
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by simpa using hb3) (by omega) (by omega)
          h1n.1 h1n.2 h2n.1 h2n.2 h3n.1 h3n.2
      have hltE0 : ¬ (b0 < 0xE0) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hltF0 : ¬ (b0 < 0xF0) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hlen4 : utf8SeqLenStepNat b0 = 4 := by
        unfold utf8SeqLenStepNat
        rw [if_neg hnot80, if_neg hltE0, if_neg hltF0]
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen4]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen4, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hb3, hnot80, hnot2, hnotE0, hnotE1EC,
          hnotED, hnotEEEF, hnotF0, h0, h0', h1, h1', h2, h2', h3, h3',
          hnottail, hlo_ok, hhi_ok, hcont2, hcont3, hcontAll, hcp]
        exact hcontAll
  | @four₂ b1 b2 b3 rest h1 h1' h2 h2' h3 h3' =>
      have hkw : k = 4 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = 0xF4 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: b3 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := b3 +: r) (by rw [hb]; rfl)
      have hb3 : get (i + 3) = b3 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 3)
          (b := b3) (rest := r) (by rw [hb]; rfl)
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have h3n : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h3 h3'
        exact ⟨h3, h3'⟩
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 4 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0x8F < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcont3 : b3.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b3.toNat h3n.1 h3n.2
      have hcontAll : ∀ x, x < 2 →
          (get (i + 2 + x)).toNat &&& 0xC0 = 0x80 := by
        intro x hx
        have hx01 : x = 0 ∨ x = 1 := by omega
        rcases hx01 with rfl | rfl
        · simpa [hb2] using hcont2
        · have hi3 : i + 2 + 1 = i + 3 := by omega
          rw [hi3]
          simpa [hb3] using hcont3
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          0x100000 + (b1.toNat - 0x80) * 0x1000 +
            (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by
        have h := utf8SeqCpStepNat_four (fun r => get (i + r)) 0xF4 b1 b2 b3
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by simpa using hb3) (by decide) (by decide)
          h1n.1 (by omega : b1.toNat ≤ 0xBF) h2n.1 h2n.2 h3n.1 h3n.2
        simpa using h
      have hlen4 : utf8SeqLenStepNat (0xF4 : UInt8) = 4 := by decide
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen4]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen4, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hb3, h1, h1', h2, h2', h3, h3',
          hnottail, hlo_ok, hhi_ok, hcont2, hcont3, hcontAll, hcp]
        exact hcontAll

private theorem list_any_reverse_nat (p : Nat → Bool) (l : List Nat) :
    l.reverse.any p = l.any p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.reverse_cons, List.any_append, ih]
      simp [List.any, Bool.or_comm]

private theorem tinyByteAt_eq_of_getElem? {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs[i]? = some b) : tinyByteAt bs i = b := by
  simp [tinyByteAt, h]

/-- The source `Tiny.string` scan agrees with the model `tinyStringGo` on
accepted model scans: it closes at the predecessor of the model's next index,
tracks the final code-point count and high-byte flag, and leaves a maximum
code point bounding every scanned code point. -/
theorem tinyStringScanAux_go (bs : Bytes) :
    ∀ (rest : List UInt8) (pos : Nat) (acc : List Nat) (fuel : Nat)
      (high : Bool) (nchars maxchar : Nat) (cs : List Nat) (e : Nat),
      rest = (bs.drop pos).toList →
      rest.length + 1 ≤ fuel →
      nchars = acc.length →
      high = acc.any (fun c => decide (0x80 ≤ c)) →
      (∀ c ∈ acc, c < 0x80 ∨ c ≤ maxchar) →
      tinyStringGo bs pos acc rest = some (cs, e) →
      ∃ mf : Nat,
        tinyStringScanAux (tinyByteAt bs) bs.length fuel pos high nchars maxchar =
          .close (e - 1) (cs.any (fun c => decide (0x80 ≤ c))) cs.length mf ∧
        maxchar ≤ mf ∧
        (∀ c ∈ cs, c < 0x80 ∨ c ≤ mf) := by
  have main : ∀ n : Nat, ∀ (rest : List UInt8), rest.length = n →
      ∀ (pos : Nat) (acc : List Nat) (fuel : Nat)
        (high : Bool) (nchars maxchar : Nat) (cs : List Nat) (e : Nat),
        rest = (bs.drop pos).toList →
        rest.length + 1 ≤ fuel →
        nchars = acc.length →
        high = acc.any (fun c => decide (0x80 ≤ c)) →
        (∀ c ∈ acc, c < 0x80 ∨ c ≤ maxchar) →
        tinyStringGo bs pos acc rest = some (cs, e) →
        ∃ mf : Nat,
          tinyStringScanAux (tinyByteAt bs) bs.length fuel pos high nchars maxchar =
            .close (e - 1) (cs.any (fun c => decide (0x80 ≤ c))) cs.length mf ∧
          maxchar ≤ mf ∧
          (∀ c ∈ cs, c < 0x80 ∨ c ≤ mf) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro rest hlen pos acc fuel high nchars maxchar cs e hrest hfuel
          hnchar hhigh hmaxv hgo
        cases rest with
        | nil => simp [tinyStringGo] at hgo
        | cons b t =>
            have hrest' : (bs.drop pos).toList = b :: t := hrest.symm
            have ht1 : t = (bs.drop (pos + 1)).toList := toList_drop_inv hrest'
            have hb : bs[pos]? = some b := by
              rw [← ByteString.head?_drop, ByteString.head?_toList, hrest']
              rfl
            have hipos : pos < bs.length :=
              (ByteString.getElem?_eq_some_iff.mp hb).1
            have hbyte : tinyByteAt bs pos = b := tinyByteAt_eq_of_getElem? hb
            cases fuel with
            | zero => simp at hfuel
            | succ f =>
                have hf : t.length + 1 ≤ f := by
                  simp only [List.length_cons] at hfuel
                  omega
                have hlen_rest : (b :: t).length = bs.length - pos := by
                  rw [← hrest']
                  simpa [ByteString.toList_length] using ByteString.length_drop bs pos
                have hn_eq : n = bs.length - pos := hlen.symm.trans hlen_rest
                have hn_le_f : n ≤ f := by
                  rw [← hlen]
                  simpa [List.length_cons] using hf
                simp only [tinyStringGo] at hgo
                by_cases hq : b = 0x22
                · rw [if_pos hq] at hgo
                  simp only [Option.some.injEq, Prod.mk.injEq] at hgo
                  obtain ⟨hcs, he⟩ := hgo
                  subst hcs
                  subst he
                  have hscan : tinyStringScanAux (tinyByteAt bs) bs.length (f + 1)
                      pos high nchars maxchar = .close pos high nchars maxchar := by
                    simp only [tinyStringScanAux]
                    rw [if_pos hipos]
                    simp [hbyte, hq]
                  refine ⟨maxchar, ?_, Nat.le_refl _, ?_⟩
                  · rw [show pos + 1 - 1 = pos by omega,
                      List.length_reverse, ← hnchar]
                    -- reorder `high` to `acc.reverse.any`
                    rw [hscan]
                    congr 1
                    rw [hhigh, list_any_reverse_nat]
                  · intro c hc
                    rw [List.mem_reverse] at hc
                    exact hmaxv c hc
                · rw [if_neg hq] at hgo
                  by_cases hbs : (b == 0x5C || decide (b < 0x20)) = true
                  · rw [if_pos hbs] at hgo
                    simp at hgo
                  · rw [if_neg hbs] at hgo
                    by_cases hlt : b < 0x80
                    · rw [if_pos hlt] at hgo
                      have hb20 : ¬ (b < 0x20) := by
                        intro hh; apply hbs; simp [hh]
                      have hb5c : ¬ (b = 0x5C) := by
                        intro hh; apply hbs; simp [hh]
                      have hltn : t.length < n := by
                        rw [List.length_cons] at hlen; omega
                      have hbtlt : b.toNat < 0x80 := by
                        simpa [UInt8.lt_iff_toNat_lt] using hlt
                      have hnchar' : nchars + 1 = (b.toNat :: acc).length := by
                        rw [hnchar]; simp
                      have hhigh' : high =
                          (b.toNat :: acc).any (fun c => decide (0x80 ≤ c)) := by
                        rw [hhigh, List.any_cons]
                        have hdec : decide (0x80 ≤ b.toNat) = false := by
                          simp; omega
                        simp [hdec]
                      have hmaxv' : ∀ c ∈ b.toNat :: acc,
                          c < 0x80 ∨ c ≤ maxchar := by
                        intro c hc
                        rcases List.mem_cons.mp hc with rfl | hc
                        · exact Or.inl hbtlt
                        · exact hmaxv c hc
                      obtain ⟨mf, hrec, hmx, hmemb⟩ :=
                        ih t.length hltn t rfl (pos + 1) (b.toNat :: acc) f
                          high (nchars + 1) maxchar cs e ht1 hf hnchar'
                          hhigh' hmaxv' hgo
                      have hscan : tinyStringScanAux (tinyByteAt bs) bs.length (f + 1)
                          pos high nchars maxchar =
                          tinyStringScanAux (tinyByteAt bs) bs.length f (pos + 1)
                            high (nchars + 1) maxchar := by
                        simp only [tinyStringScanAux]
                        rw [if_pos hipos]
                        rw [hbyte, if_neg hq, if_neg hb20, if_neg hb5c,
                          if_pos hlt]
                      exact ⟨mf, by rw [hscan]; exact hrec, hmx, hmemb⟩
                    · rw [if_neg hlt] at hgo
                      cases hu : utf8Step bs pos bs.length with
                      | none =>
                          rw [hu] at hgo
                          simp at hgo
                      | some p =>
                          obtain ⟨cp, k⟩ := p
                          simp only [hu] at hgo
                          by_cases hncT : IsNoncharacter cp = true
                          · rw [if_pos hncT] at hgo
                            simp at hgo
                          · rw [if_neg hncT] at hgo
                            have hnc : IsNoncharacter cp = false := by
                              cases hh : IsNoncharacter cp <;> simp_all
                            obtain ⟨hchar, hbound, hk1, hk4⟩ := utf8Step_char hu
                            have hlead : (0x80 : UInt8) ≤ b := by
                              rw [UInt8.le_iff_toNat_le]
                              exact Nat.not_lt.mp (by
                                simpa [UInt8.lt_iff_toNat_lt] using hlt)
                            have hhead : (bs.drop pos).head? = some b := by
                              rw [ByteString.head?_drop, hb]
                            have hcp80 : 0x80 ≤ cp :=
                              utf8Char_cp_ge_0x80_of_lead hchar hhead hlead
                            have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                            have hstrict := (tiny_utf8Denote_of_utf8Step hu).2
                            have hnonchar : tinyIsNoncharacter cp = false := by
                              rw [tinyIsNoncharacter_eq_IsNoncharacter]; exact hnc
                            have htail_len : ∀ w : Nat,
                                (bs.drop (pos + w)).toList.length =
                                  bs.length - (pos + w) := by
                              intro w
                              simpa [ByteString.toList_length] using
                                ByteString.length_drop bs (pos + w)
                            rcases hk with rfl | rfl | rfl | rfl
                            · simp at hgo
                            · have h2le : 2 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 2 ≤ bs.length := by simpa using hbound
                                omega
                              obtain ⟨x, y, hxy⟩ := exists_two_of_length
                                (by rw [ByteString.toList_length]
                                    exact take_length_of_le h2le)
                              have hdec : b :: t =
                                  ((bs.drop pos).take 2).toList ++
                                    (bs.drop (pos + 2)).toList := by
                                rw [← hrest', ← toList_drop_split]
                              rw [hxy] at hdec
                              simp only [List.cons_append, List.nil_append] at hdec
                              injection hdec with _ ht2
                              rw [ht2] at hgo
                              simp only at hgo
                              have hbnd : pos + 2 ≤ bs.length := by simpa using hbound
                              have hltn : (bs.drop (pos + 2)).toList.length < n := by
                                rw [htail_len 2]; omega
                              have hfuel' : (bs.drop (pos + 2)).toList.length + 1 ≤ f := by
                                rw [htail_len 2]; omega
                              have hnchar' : nchars + 1 = (cp :: acc).length := by
                                rw [hnchar]; simp
                              have hhigh' : true =
                                  (cp :: acc).any (fun c => decide (0x80 ≤ c)) := by
                                rw [List.any_cons]
                                have hdec : decide (0x80 ≤ cp) = true := by
                                  simp; omega
                                simp [hdec]
                              have hmaxv' : ∀ c ∈ cp :: acc,
                                  c < 0x80 ∨ c ≤ Nat.max maxchar cp := by
                                intro c hc
                                rcases List.mem_cons.mp hc with rfl | hc
                                · exact Or.inr (Nat.le_max_right _ _)
                                · rcases hmaxv c hc with hlow | hhi
                                  · exact Or.inl hlow
                                  · exact Or.inr (Nat.le_trans hhi (Nat.le_max_left _ _))
                              obtain ⟨mf, hrec, hmx, hmemb⟩ :=
                                ih (bs.drop (pos + 2)).toList.length hltn
                                  (bs.drop (pos + 2)).toList rfl (pos + 2)
                                  (cp :: acc) f true (nchars + 1)
                                  (Nat.max maxchar cp) cs e rfl hfuel' hnchar'
                                  hhigh' hmaxv' hgo
                              have hscan : tinyStringScanAux (tinyByteAt bs) bs.length
                                  (f + 1) pos high nchars maxchar =
                                  tinyStringScanAux (tinyByteAt bs) bs.length f
                                    (pos + 2) true (nchars + 1) (Nat.max maxchar cp) := by
                                simp only [tinyStringScanAux]
                                rw [if_pos hipos]
                                rw [hbyte, if_neg hq, if_neg (by
                                  intro hh; apply hbs; simp [hh]),
                                  if_neg (by intro hh; apply hbs; simp [hh]),
                                  if_neg hlt]
                                rw [hstrict]
                                simp only
                                rw [if_neg (by simp [hnonchar])]
                              exact ⟨mf, by rw [hscan]; exact hrec,
                                Nat.le_trans (Nat.le_max_left _ _) hmx, hmemb⟩
                            · have h3le : 3 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 3 ≤ bs.length := by simpa using hbound
                                omega
                              obtain ⟨x, y, z, hxyz⟩ := exists_three_of_length
                                (by rw [ByteString.toList_length]
                                    exact take_length_of_le h3le)
                              have hdec : b :: t =
                                  ((bs.drop pos).take 3).toList ++
                                    (bs.drop (pos + 3)).toList := by
                                rw [← hrest', ← toList_drop_split]
                              rw [hxyz] at hdec
                              simp only [List.cons_append, List.nil_append] at hdec
                              injection hdec with _ ht3
                              rw [ht3] at hgo
                              simp only at hgo
                              have hbnd : pos + 3 ≤ bs.length := by simpa using hbound
                              have hltn : (bs.drop (pos + 3)).toList.length < n := by
                                rw [htail_len 3]; omega
                              have hfuel' : (bs.drop (pos + 3)).toList.length + 1 ≤ f := by
                                rw [htail_len 3]; omega
                              have hnchar' : nchars + 1 = (cp :: acc).length := by
                                rw [hnchar]; simp
                              have hhigh' : true =
                                  (cp :: acc).any (fun c => decide (0x80 ≤ c)) := by
                                rw [List.any_cons]
                                have hdec : decide (0x80 ≤ cp) = true := by
                                  simp; omega
                                simp [hdec]
                              have hmaxv' : ∀ c ∈ cp :: acc,
                                  c < 0x80 ∨ c ≤ Nat.max maxchar cp := by
                                intro c hc
                                rcases List.mem_cons.mp hc with rfl | hc
                                · exact Or.inr (Nat.le_max_right _ _)
                                · rcases hmaxv c hc with hlow | hhi
                                  · exact Or.inl hlow
                                  · exact Or.inr (Nat.le_trans hhi (Nat.le_max_left _ _))
                              obtain ⟨mf, hrec, hmx, hmemb⟩ :=
                                ih (bs.drop (pos + 3)).toList.length hltn
                                  (bs.drop (pos + 3)).toList rfl (pos + 3)
                                  (cp :: acc) f true (nchars + 1)
                                  (Nat.max maxchar cp) cs e rfl hfuel' hnchar'
                                  hhigh' hmaxv' hgo
                              have hscan : tinyStringScanAux (tinyByteAt bs) bs.length
                                  (f + 1) pos high nchars maxchar =
                                  tinyStringScanAux (tinyByteAt bs) bs.length f
                                    (pos + 3) true (nchars + 1) (Nat.max maxchar cp) := by
                                simp only [tinyStringScanAux]
                                rw [if_pos hipos]
                                rw [hbyte, if_neg hq, if_neg (by
                                  intro hh; apply hbs; simp [hh]),
                                  if_neg (by intro hh; apply hbs; simp [hh]),
                                  if_neg hlt]
                                rw [hstrict]
                                simp only
                                rw [if_neg (by simp [hnonchar])]
                              exact ⟨mf, by rw [hscan]; exact hrec,
                                Nat.le_trans (Nat.le_max_left _ _) hmx, hmemb⟩
                            · have h4le : 4 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 4 ≤ bs.length := by simpa using hbound
                                omega
                              obtain ⟨x, y, z, w, hxyzw⟩ := exists_four_of_length
                                (by rw [ByteString.toList_length]
                                    exact take_length_of_le h4le)
                              have hdec : b :: t =
                                  ((bs.drop pos).take 4).toList ++
                                    (bs.drop (pos + 4)).toList := by
                                rw [← hrest', ← toList_drop_split]
                              rw [hxyzw] at hdec
                              simp only [List.cons_append, List.nil_append] at hdec
                              injection hdec with _ ht4
                              rw [ht4] at hgo
                              simp only at hgo
                              have hbnd : pos + 4 ≤ bs.length := by simpa using hbound
                              have hltn : (bs.drop (pos + 4)).toList.length < n := by
                                rw [htail_len 4]; omega
                              have hfuel' : (bs.drop (pos + 4)).toList.length + 1 ≤ f := by
                                rw [htail_len 4]; omega
                              have hnchar' : nchars + 1 = (cp :: acc).length := by
                                rw [hnchar]; simp
                              have hhigh' : true =
                                  (cp :: acc).any (fun c => decide (0x80 ≤ c)) := by
                                rw [List.any_cons]
                                have hdec : decide (0x80 ≤ cp) = true := by
                                  simp; omega
                                simp [hdec]
                              have hmaxv' : ∀ c ∈ cp :: acc,
                                  c < 0x80 ∨ c ≤ Nat.max maxchar cp := by
                                intro c hc
                                rcases List.mem_cons.mp hc with rfl | hc
                                · exact Or.inr (Nat.le_max_right _ _)
                                · rcases hmaxv c hc with hlow | hhi
                                  · exact Or.inl hlow
                                  · exact Or.inr (Nat.le_trans hhi (Nat.le_max_left _ _))
                              obtain ⟨mf, hrec, hmx, hmemb⟩ :=
                                ih (bs.drop (pos + 4)).toList.length hltn
                                  (bs.drop (pos + 4)).toList rfl (pos + 4)
                                  (cp :: acc) f true (nchars + 1)
                                  (Nat.max maxchar cp) cs e rfl hfuel' hnchar'
                                  hhigh' hmaxv' hgo
                              have hscan : tinyStringScanAux (tinyByteAt bs) bs.length
                                  (f + 1) pos high nchars maxchar =
                                  tinyStringScanAux (tinyByteAt bs) bs.length f
                                    (pos + 4) true (nchars + 1) (Nat.max maxchar cp) := by
                                simp only [tinyStringScanAux]
                                rw [if_pos hipos]
                                rw [hbyte, if_neg hq, if_neg (by
                                  intro hh; apply hbs; simp [hh]),
                                  if_neg (by intro hh; apply hbs; simp [hh]),
                                  if_neg hlt]
                                rw [hstrict]
                                simp only
                                rw [if_neg (by simp [hnonchar])]
                              exact ⟨mf, by rw [hscan]; exact hrec,
                                Nat.le_trans (Nat.le_max_left _ _) hmx, hmemb⟩
  intro rest pos acc fuel high nchars maxchar cs e
  exact main rest.length rest rfl pos acc fuel high nchars maxchar cs e

/-- The accepted model scan of a quote-free body yields the strict UTF-8
reading of the body slice. -/
private theorem tinyStringGo_utf8Reads (bs : Bytes) :
    ∀ (rest : List UInt8) (pos : Nat) (acc : List Nat) (cs : List Nat) (e : Nat),
      rest = (bs.drop pos).toList →
      tinyStringGo bs pos acc rest = some (cs, e) →
      ∃ body : List Nat,
        Utf8Reads ((bs.drop pos).take (e - 1 - pos)) body ∧
        cs = acc.reverse ++ body ∧ pos < e := by
  have main : ∀ n : Nat, ∀ (rest : List UInt8), rest.length = n →
      ∀ (pos : Nat) (acc : List Nat) (cs : List Nat) (e : Nat),
        rest = (bs.drop pos).toList →
        tinyStringGo bs pos acc rest = some (cs, e) →
        ∃ body : List Nat,
          Utf8Reads ((bs.drop pos).take (e - 1 - pos)) body ∧
          cs = acc.reverse ++ body ∧ pos < e := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro rest hlen pos acc cs e hrest hgo
        cases rest with
        | nil => simp [tinyStringGo] at hgo
        | cons b t =>
            have hrest' : (bs.drop pos).toList = b :: t := hrest.symm
            have ht1 : t = (bs.drop (pos + 1)).toList := toList_drop_inv hrest'
            have hb : bs[pos]? = some b := by
              rw [← ByteString.head?_drop, ByteString.head?_toList, hrest']
              rfl
            have hipos : pos < bs.length :=
              (ByteString.getElem?_eq_some_iff.mp hb).1
            have hlen_rest : (b :: t).length = bs.length - pos := by
              rw [← hrest']
              simpa [ByteString.toList_length] using ByteString.length_drop bs pos
            have hn_eq : n = bs.length - pos := hlen.symm.trans hlen_rest
            have htail_len : ∀ w : Nat,
                (bs.drop (pos + w)).toList.length = bs.length - (pos + w) := by
              intro w
              simpa [ByteString.toList_length] using ByteString.length_drop bs (pos + w)
            simp only [tinyStringGo] at hgo
            by_cases hq : b = 0x22
            · rw [if_pos hq] at hgo
              simp only [Option.some.injEq, Prod.mk.injEq] at hgo
              obtain ⟨hcs, he⟩ := hgo
              subst hcs
              subst he
              refine ⟨[], ?_, by simp, by omega⟩
              rw [show pos + 1 - 1 - pos = 0 by omega, ByteString.take_zero]
              exact Utf8Reads.nil
            · rw [if_neg hq] at hgo
              by_cases hbs : (b == 0x5C || decide (b < 0x20)) = true
              · rw [if_pos hbs] at hgo
                simp at hgo
              · rw [if_neg hbs] at hgo
                by_cases hlt : b < 0x80
                · rw [if_pos hlt] at hgo
                  have hltn : t.length < n := by
                    rw [List.length_cons] at hlen; omega
                  obtain ⟨body, hreads, hcs, hgt⟩ :=
                    ih t.length hltn t rfl (pos + 1) (b.toNat :: acc) cs e ht1 hgo
                  refine ⟨b.toNat :: body, ?_, ?_, by omega⟩
                  · have hslice : (bs.drop pos).take (e - 1 - pos) =
                        b +: ((bs.drop (pos + 1)).take (e - 1 - (pos + 1))) := by
                      have hlen' : e - 1 - pos =
                          (e - 1 - (pos + 1)) + 1 := by omega
                      rw [hlen', take_succ_drop hb]
                    rw [hslice]
                    exact Utf8Reads.cons (Utf8Char.one hlt) hreads
                  · rw [hcs, List.reverse_cons, List.append_assoc]
                    rfl
                · rw [if_neg hlt] at hgo
                  cases hu : utf8Step bs pos bs.length with
                  | none =>
                      rw [hu] at hgo
                      simp at hgo
                  | some p =>
                      obtain ⟨cp, k⟩ := p
                      simp only [hu] at hgo
                      by_cases hncT : IsNoncharacter cp = true
                      · rw [if_pos hncT] at hgo
                        simp at hgo
                      · rw [if_neg hncT] at hgo
                        obtain ⟨hchar, hbound, hk1, hk4⟩ := utf8Step_char hu
                        have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                        rcases hk with rfl | rfl | rfl | rfl
                        · simp at hgo
                        · obtain ⟨x, y, hxy⟩ := exists_two_of_length
                            (by
                              have h2le : 2 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 2 ≤ bs.length := by simpa using hbound
                                omega
                              rw [ByteString.toList_length]
                              exact take_length_of_le h2le)
                          have hdec : b :: t =
                              ((bs.drop pos).take 2).toList ++
                                (bs.drop (pos + 2)).toList := by
                            rw [← hrest', ← toList_drop_split]
                          rw [hxy] at hdec
                          simp only [List.cons_append, List.nil_append] at hdec
                          injection hdec with _ ht2
                          rw [ht2] at hgo
                          simp only at hgo
                          have hltn : (bs.drop (pos + 2)).toList.length < n := by
                            have hbnd : pos + 2 ≤ bs.length := by simpa using hbound
                            rw [htail_len 2]
                            omega
                          obtain ⟨body, hreads, hcs, hgt⟩ :=
                            ih (bs.drop (pos + 2)).toList.length hltn
                              (bs.drop (pos + 2)).toList rfl (pos + 2)
                              (cp :: acc) cs e rfl hgo
                          have hchar' : Utf8Char (bs.drop pos) cp (bs.drop (pos + 2)) := by
                            rw [ByteString.drop_drop] at hchar
                            exact hchar
                          obtain ⟨cb, hcb, hall⟩ := string_utf8Char_append hchar'
                          have hcblen : cb.length = 2 := by
                            have h := congrArg ByteString.length hcb
                            rw [ByteString.length_append, ByteString.length_drop,
                              ByteString.length_drop] at h
                            omega
                          have htake : (bs.drop pos).take 2 = cb := by
                            rw [← hcblen]
                            rw [hcb]
                            exact take_left cb (bs.drop (pos + 2))
                          refine ⟨cp :: body, ?_, ?_, by omega⟩
                          · have hsplit := take_drop_split bs (i := pos)
                              (n := pos + 2) (m := e - 1) (by omega) (by omega)
                            rw [show pos + 2 - pos = 2 by omega, htake,
                              show e - 1 - (pos + 2) = e - 1 - (pos + 2) by rfl] at hsplit
                            rw [hsplit]
                            exact Utf8Reads.cons (hall _) hreads
                          · rw [hcs, List.reverse_cons, List.append_assoc]
                            rfl
                        · obtain ⟨x, y, z, hxyz⟩ := exists_three_of_length
                            (by
                              have h3le : 3 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 3 ≤ bs.length := by simpa using hbound
                                omega
                              rw [ByteString.toList_length]
                              exact take_length_of_le h3le)
                          have hdec : b :: t =
                              ((bs.drop pos).take 3).toList ++
                                (bs.drop (pos + 3)).toList := by
                            rw [← hrest', ← toList_drop_split]
                          rw [hxyz] at hdec
                          simp only [List.cons_append, List.nil_append] at hdec
                          injection hdec with _ ht3
                          rw [ht3] at hgo
                          simp only at hgo
                          have hltn : (bs.drop (pos + 3)).toList.length < n := by
                            have hbnd : pos + 3 ≤ bs.length := by simpa using hbound
                            rw [htail_len 3]
                            omega
                          obtain ⟨body, hreads, hcs, hgt⟩ :=
                            ih (bs.drop (pos + 3)).toList.length hltn
                              (bs.drop (pos + 3)).toList rfl (pos + 3)
                              (cp :: acc) cs e rfl hgo
                          have hchar' : Utf8Char (bs.drop pos) cp (bs.drop (pos + 3)) := by
                            rw [ByteString.drop_drop] at hchar
                            exact hchar
                          obtain ⟨cb, hcb, hall⟩ := string_utf8Char_append hchar'
                          have hcblen : cb.length = 3 := by
                            have h := congrArg ByteString.length hcb
                            rw [ByteString.length_append, ByteString.length_drop,
                              ByteString.length_drop] at h
                            omega
                          have htake : (bs.drop pos).take 3 = cb := by
                            rw [← hcblen]
                            rw [hcb]
                            exact take_left cb (bs.drop (pos + 3))
                          refine ⟨cp :: body, ?_, ?_, by omega⟩
                          · have hsplit := take_drop_split bs (i := pos)
                              (n := pos + 3) (m := e - 1) (by omega) (by omega)
                            rw [show pos + 3 - pos = 3 by omega, htake] at hsplit
                            rw [hsplit]
                            exact Utf8Reads.cons (hall _) hreads
                          · rw [hcs, List.reverse_cons, List.append_assoc]
                            rfl
                        · obtain ⟨x, y, z, w, hxyzw⟩ := exists_four_of_length
                            (by
                              have h4le : 4 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 4 ≤ bs.length := by simpa using hbound
                                omega
                              rw [ByteString.toList_length]
                              exact take_length_of_le h4le)
                          have hdec : b :: t =
                              ((bs.drop pos).take 4).toList ++
                                (bs.drop (pos + 4)).toList := by
                            rw [← hrest', ← toList_drop_split]
                          rw [hxyzw] at hdec
                          simp only [List.cons_append, List.nil_append] at hdec
                          injection hdec with _ ht4
                          rw [ht4] at hgo
                          simp only at hgo
                          have hltn : (bs.drop (pos + 4)).toList.length < n := by
                            have hbnd : pos + 4 ≤ bs.length := by simpa using hbound
                            rw [htail_len 4]
                            omega
                          obtain ⟨body, hreads, hcs, hgt⟩ :=
                            ih (bs.drop (pos + 4)).toList.length hltn
                              (bs.drop (pos + 4)).toList rfl (pos + 4)
                              (cp :: acc) cs e rfl hgo
                          have hchar' : Utf8Char (bs.drop pos) cp (bs.drop (pos + 4)) := by
                            rw [ByteString.drop_drop] at hchar
                            exact hchar
                          obtain ⟨cb, hcb, hall⟩ := string_utf8Char_append hchar'
                          have hcblen : cb.length = 4 := by
                            have h := congrArg ByteString.length hcb
                            rw [ByteString.length_append, ByteString.length_drop,
                              ByteString.length_drop] at h
                            omega
                          have htake : (bs.drop pos).take 4 = cb := by
                            rw [← hcblen]
                            rw [hcb]
                            exact take_left cb (bs.drop (pos + 4))
                          refine ⟨cp :: body, ?_, ?_, by omega⟩
                          · have hsplit := take_drop_split bs (i := pos)
                              (n := pos + 4) (m := e - 1) (by omega) (by omega)
                            rw [show pos + 4 - pos = 4 by omega, htake] at hsplit
                            rw [hsplit]
                            exact Utf8Reads.cons (hall _) hreads
                          · rw [hcs, List.reverse_cons, List.append_assoc]
                            rfl
  intro rest pos acc cs e hrest hgo
  exact main rest.length rest rfl pos acc cs e hrest hgo

private theorem decodeBodyFrom_mono {bs : Bytes} {to fuel i : Nat} {cs : List Nat}
    (h : decodeBodyFrom bs to fuel i = some cs) :
    decodeBodyFrom bs to (fuel + 1) i = some cs := by
  induction fuel generalizing i cs with
  | zero =>
      unfold decodeBodyFrom at h ⊢
      by_cases hi : i ≥ to
      · rw [if_pos hi] at h ⊢
        exact h
      · rw [if_neg hi] at h
        cases h
  | succ f ih =>
      unfold decodeBodyFrom at h ⊢
      by_cases hi : i ≥ to
      · rw [if_pos hi] at h ⊢
        exact h
      · rw [if_neg hi] at h ⊢
        cases hu : utf8Step bs i to with
        | none => rw [hu] at h; simp at h
        | some p =>
            obtain ⟨cp, k⟩ := p
            rw [hu] at h
            dsimp only at h ⊢
            cases hrec : decodeBodyFrom bs to f (i + k) with
            | none => rw [hrec] at h; simp at h
            | some cs' =>
                rw [hrec] at h
                simp only [Option.map_some, Option.some.injEq] at h
                rw [ih hrec]
                simpa [Option.map_some, Option.some.injEq] using h

private theorem utf8TraceFuel_decodeBody {bs : Bytes} {i len fuel : Nat}
    {cs : List Nat}
    (h : decodeBodyFrom bs len fuel i = some cs) :
    (utf8TraceFuel (tinyByteAt bs) i len fuel).1.map (fun r => r.cp) = cs := by
  induction fuel generalizing i cs with
  | zero =>
      unfold decodeBodyFrom at h
      by_cases hi : i ≥ len
      · rw [if_pos hi] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [utf8TraceFuel]
      · rw [if_neg hi] at h
        cases h
  | succ f ih =>
      unfold decodeBodyFrom at h
      by_cases hi : i ≥ len
      · rw [if_pos hi] at h
        simp only [Option.some.injEq] at h
        subst h
        have hnot : ¬ i < len := by omega
        simp [utf8TraceFuel, hnot]
      · rw [if_neg hi] at h
        cases hu : utf8Step bs i len with
        | none => rw [hu] at h; simp at h
        | some p =>
            obtain ⟨cp, k⟩ := p
            rw [hu] at h
            dsimp only at h
            cases hrec : decodeBodyFrom bs len f (i + k) with
            | none => rw [hrec] at h; simp at h
            | some cs' =>
                rw [hrec] at h
                simp only [Option.map_some, Option.some.injEq] at h
                subst h
                have hden := (tiny_utf8Denote_of_utf8Step hu).1
                have hilt : i < len := by omega
                have htail := ih hrec
                rw [utf8TraceFuel]
                simp only [if_pos hilt, hden, List.map_cons]
                rw [htail]

private theorem utf8Reads_cp_le_max {B : Bytes} {cs : List Nat}
    (h : Utf8Reads B cs) : ∀ c ∈ cs, c ≤ 0x10FFFF := by
  induction h with
  | nil => intro c hc; cases hc
  | cons hchar hrest ih =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · have hsc := utf8Char_scalar hchar
        exact hsc.1
      · exact ih c hc'

private theorem utf8TraceFuel_body_eq_decodeBody (body : List UInt8)
    {cs : List Nat}
    (h : decodeBody (ByteString.literal body) 0 body.length = some cs) :
    (utf8TraceFuel (tinyByteAt (ByteString.literal body)) 0 body.length
        (body.length + 1)).1.map (fun r => r.cp) = cs := by
  unfold decodeBody at h
  have hmono := decodeBodyFrom_mono h
  have h' : decodeBodyFrom (ByteString.literal body) body.length
      (body.length + 1) 0 = some cs := by
    simpa using hmono
  exact utf8TraceFuel_decodeBody h'

private theorem tinyDocArena_asciiSourceByte (bytes : List UInt8) (k : Nat) :
    asciiSourceByte (tinyDocArena bytes).2 (tinyDocArena bytes).1 k =
      bytes.getD k 0 := by
  unfold asciiSourceByte memByte
  exact tinyDocArena_utf8MemByte bytes k

private theorem tinyStringBytesFrom_tinyByteAt_eq (bs : Bytes) (pos len : Nat)
    (hlen : pos + len ≤ bs.length) :
    tinyStringBytesFrom (tinyByteAt bs) pos len =
      ((bs.drop pos).take len).toList := by
  unfold tinyStringBytesFrom
  have hlenR : (((bs.drop pos).take len).toList).length = len := by
    rw [ByteString.toList_length]
    have h1 := ByteString.length_take (bs.drop pos) len
    have h2 := ByteString.length_drop bs pos
    have hmin : min len (bs.drop pos).length = len := by
      rw [Nat.min_eq_left]
      omega
    exact h1.trans hmin
  apply List.ext_getElem?
  intro k
  by_cases hk : k < len
  · have hkR : k < (((bs.drop pos).take len).toList).length := by rw [hlenR]; exact hk
    rw [List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some]
    have hRq : (((bs.drop pos).take len).toList)[k]? =
        some (tinyByteAt bs (pos + k)) := by
      rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_take, if_pos hk]
      rw [← ByteString.toList_getElem?_eq_getElem? (bs.drop pos) k]
      rw [ByteString.toList_drop, List.getElem?_drop]
      have hkList : pos + k < bs.toList.length := by
        have hlen' : pos + len ≤ bs.toList.length := by
          rw [ByteString.toList_length]; exact hlen
        omega
      have hsome : bs[pos + k]? = some (bs.toList[pos + k]'hkList) := by
        have h := ByteString.toList_getElem?_eq_getElem? bs (pos + k)
        rw [List.getElem?_eq_getElem hkList] at h
        exact h.symm
      rw [ByteString.toList_getElem?_eq_getElem? bs (pos + k), hsome]
      simp [tinyByteAt, hsome]
    rw [hRq]
  · have hkR : ¬ k < (((bs.drop pos).take len).toList).length := by
      rw [hlenR]; omega
    rw [List.getElem?_map]
    rw [List.getElem?_eq_none (show (List.range len).length ≤ k by simp; omega)]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hkR)]
    simp

private theorem land_unicodeKnownMask_eq_self {mf c : Nat}
    (hcm : c ≤ mf) (hcMax : c ≤ 0x10FFFF) :
    Nat.land c (unicodeKnownMask (unicodeWidthC mf)) = c := by
  unfold unicodeWidthC unicodeKnownMask
  by_cases hbig : mf > 0x10FFFF
  · simp only [hbig, ↓reduceIte]
    have hlt : c < 2 ^ 32 := by omega
    have hmask : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
    rw [hmask]
    simpa [Nat.land_eq] using Nat.and_two_pow_sub_one_of_lt_two_pow hlt
  · simp only [hbig, ↓reduceIte]
    by_cases h100 : mf < 0x100
    · simp only [h100, ↓reduceIte]
      have hlt : c < 2 ^ 8 := by omega
      have hmask : (0xFF : Nat) = 2 ^ 8 - 1 := by decide
      rw [hmask]
      simpa [Nat.land_eq] using Nat.and_two_pow_sub_one_of_lt_two_pow hlt
    · simp only [h100, ↓reduceIte]
      by_cases h10000 : mf < 0x10000
      · simp only [h10000, ↓reduceIte]
        have hlt : c < 2 ^ 16 := by omega
        have hmask : (0xFFFF : Nat) = 2 ^ 16 - 1 := by decide
        rw [hmask]
        simpa [Nat.land_eq] using Nat.and_two_pow_sub_one_of_lt_two_pow hlt
      · simp only [h10000, ↓reduceIte]
        have hlt : c < 2 ^ 32 := by omega
        have hmask : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
        rw [hmask]
        simpa [Nat.land_eq] using Nat.and_two_pow_sub_one_of_lt_two_pow hlt

private theorem tinyByteAt_literal (l : List UInt8) (k : Nat) :
    tinyByteAt (ByteString.literal l) k = l.getD k 0 := by
  unfold tinyByteAt
  simp [ByteString.getElem?_literal, List.getD_eq_getElem?_getD]

private theorem bytestring_take_length (bs : Bytes) : bs.take bs.length = bs := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_take]
  exact List.take_of_length_le (by simp [ByteString.toList_length])

private theorem list_any_false_iff_nat (p : Nat → Bool) (l : List Nat) :
    l.any p = false ↔ ∀ a ∈ l, p a = false := by
  constructor
  · intro h a ha
    cases hp : p a with
    | false => rfl
    | true =>
        have htrue : l.any p = true := List.any_eq_true.mpr ⟨a, ha, hp⟩
        rw [htrue] at h
        cases h
  · intro h
    cases hany : l.any p with
    | false => rfl
    | true =>
        obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp hany
        have hfa := h a ha
        rw [hp] at hfa
        cases hfa

private theorem utf8Reads_ascii_eq {B : Bytes} {cs : List Nat}
    (h : Utf8Reads B cs) (hlt : ∀ c ∈ cs, c < 0x80) :
    cs = B.toList.map UInt8.toNat := by
  induction h with
  | nil => simp
  | @cons b rest c cs hchar hrest ih =>
      have hc : c < 0x80 := hlt c (by simp)
      have hrestlt : ∀ c' ∈ cs, c' < 0x80 := by
        intro c' hc'; exact hlt c' (by simp [hc'])
      cases hchar with
      | one hb =>
          rw [ByteString.toList_cons, List.map_cons, ih hrestlt]
      | two h0 h0' h1 h1' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0' h1 h1'
          omega
      | three₀ h1 h1' h2 h2' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1' h2 h2'
          omega
      | three₁ h0 h0' h1 h1' h2 h2' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0' h1 h1' h2 h2'
          omega
      | three₂ h1 h1' h2 h2' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1' h2 h2'
          omega
      | three₃ h0 h0' h1 h1' h2 h2' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0' h1 h1' h2 h2'
          omega
      | four₀ h1 h1' h2 h2' h3 h3' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1' h2 h2' h3 h3'
          omega
      | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0' h1 h1' h2 h2' h3 h3'
          omega
      | four₂ h1 h1' h2 h2' h3 h3' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1' h2 h2' h3 h3'
          omega

private theorem unicodeWidthC_le_of_le {c mf : Nat} (hcm : c ≤ mf)
    (hcMax : c ≤ 0x10FFFF) :
    c ≤ unicodeWidthC mf := by
  unfold unicodeWidthC
  by_cases hbig : mf > 0x10FFFF
  · simp [hbig]; exact hcMax
  · simp [hbig]; exact hcm

private theorem unicodeWidthC_gt_7F_of_ge {mf : Nat} (hmf : 0x80 ≤ mf) :
    ¬ unicodeWidthC mf ≤ 0x7F := by
  unfold unicodeWidthC
  by_cases hbig : mf > 0x10FFFF
  · simp [hbig]
  · simp [hbig]; omega

private theorem list_map_knownMask_id {cs : List Nat} {mf : Nat}
    (hle : ∀ c ∈ cs, c ≤ mf) (hmax : ∀ c ∈ cs, c ≤ 0x10FFFF) :
    cs.map (fun c => Nat.land c (unicodeKnownMask (unicodeWidthC mf))) = cs := by
  induction cs with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons]
      have ha := land_unicodeKnownMask_eq_self (hle a (by simp)) (hmax a (by simp))
      rw [ha]
      congr 1
      exact ih (fun c hc => hle c (by simp [hc]))
        (fun c hc => hmax c (by simp [hc]))

private theorem tinyKnownCodePoints_of_utf8Reads
    {B : Bytes} {cs : List Nat} {mf : Nat}
    (hreads : Utf8Reads B cs)
    (hbound : ∀ c ∈ cs, c < 0x80 ∨ c ≤ mf)
    (hany : cs.any (fun c => decide (0x80 ≤ c)) = true)
    (hmax : ∀ c ∈ cs, c ≤ 0x10FFFF) :
    tinyKnownCodePoints B.toList B.length mf = cs := by
  have hmf80 : 0x80 ≤ mf := by
    obtain ⟨c, hc, hdec⟩ := List.any_eq_true.mp hany
    have h80 : 0x80 ≤ c := of_decide_eq_true hdec
    rcases hbound c hc with h | h <;> omega
  have hle : ∀ c ∈ cs, c ≤ mf := by
    intro c hc; rcases hbound c hc with h | h <;> omega
  have hreadsL : Utf8Reads (ByteString.literal B.toList) cs := by
    rw [ByteString.literal_toList]
    exact hreads
  have hdec : decodeBody (ByteString.literal B.toList) 0 B.toList.length = some cs := by
    rw [decodeBody_spec_fixed (ByteString.literal B.toList) 0 B.toList.length cs
      (by rw [literal_length]; exact Nat.le_refl _)]
    have hslice : ((ByteString.literal B.toList).drop 0).take
        (B.toList.length - 0) = ByteString.literal B.toList := by
      rw [Nat.sub_zero, ByteString.drop_zero]
      rw [← literal_length]
      exact bytestring_take_length _
    rw [hslice]
    exact hreadsL
  have htrace := utf8TraceFuel_body_eq_decodeBody B.toList hdec
  have hfn : (fun k => asciiSourceByte (tinyDocArena B.toList).2
      (tinyDocArena B.toList).1 k) =
      tinyByteAt (ByteString.literal B.toList) := by
    funext k
    rw [tinyDocArena_asciiSourceByte]
    exact (tinyByteAt_literal B.toList k).symm
  unfold tinyKnownCodePoints tinyBytesArena
  rw [unicodeKnownValues_eq_trace]
  rw [hfn]
  have hlen : B.length = B.toList.length := (ByteString.toList_length B).symm
  rw [hlen]
  rw [show (utf8TraceFuel (tinyByteAt (ByteString.literal B.toList)) 0 B.toList.length
        (B.toList.length + 1)).1.map
          (fun r => Nat.land r.cp (unicodeKnownMask (unicodeWidthC mf))) =
      ((utf8TraceFuel (tinyByteAt (ByteString.literal B.toList)) 0 B.toList.length
        (B.toList.length + 1)).1.map (fun r => r.cp)).map
          (fun c => Nat.land c (unicodeKnownMask (unicodeWidthC mf))) by
    rw [List.map_map]; rfl]
  rw [htrace]
  exact list_map_knownMask_id hle hmax

private theorem tinyKnownCodePointsOkB_of_eq {B : Bytes} {cs : List Nat} {mf : Nat}
    (hknown : tinyKnownCodePoints B.toList B.length mf = cs)
    (hle : ∀ c ∈ cs, c ≤ unicodeWidthC mf) :
    tinyKnownCodePointsOkB B.toList B.length cs.length mf = true := by
  unfold tinyKnownCodePointsOkB
  dsimp only
  rw [Bool.and_eq_true_iff]
  constructor
  · rw [hknown]
    simp
  · rw [hknown, List.all_eq_true]
    intro c hc
    exact decide_eq_true (hle c hc)

private theorem tinyValueFuel_string_dispatch
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {fuel : Nat} {ks : TinyKeyClientState}
    (hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n)
    (hbyte : ks.st.cur.bytes ks.st.cur.i = 0x22) :
    tinyValueFuel S E ops (fuel + 1) ks =
      tinyStringStep S E ops false ks := by
  unfold tinyValueFuel
  rw [if_neg hguard]
  rw [hbyte]
  simp

theorem tinyValueFuel_string_branch (fuel : Nat) :
    TinyStringBranch fuel := by
  intro m0 ks bs i v j hinv hitems herr hn hbytes hi hbound hquote hstrbm
  have hilt : i < bs.length := (ByteString.getElem?_eq_some_iff.mp hquote).1
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]; omega
  have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x22 := by
    rw [hbytes, hi]
    exact tinyByteAt_eq_of_getElem? hquote
  unfold tinyString at hstrbm
  cases hgo : tinyStringGo bs (i + 1) [] (bs.drop (i + 1)).toList with
  | none => rw [hgo] at hstrbm; simp at hstrbm
  | some p =>
      obtain ⟨cs, j0⟩ := p
      rw [hgo] at hstrbm
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstrbm
      obtain ⟨hv, hj⟩ := hstrbm
      subst hv
      subst hj
      obtain ⟨body, hreads_body, hcs_body, hposlt⟩ :=
        tinyStringGo_utf8Reads bs (bs.drop (i + 1)).toList (i + 1) [] cs j0 rfl hgo
      have hcsEq : cs = body := by simpa using hcs_body
      rw [← hcsEq] at hreads_body
      have hfuel : ((bs.drop (i + 1)).toList).length + 1 ≤
          bs.length - (i + 1) + 1 := by
        rw [toList_drop_length_eq bs (i + 1) (by omega)]
        omega
      obtain ⟨mf, hscan, -, hmfbound⟩ :=
        tinyStringScanAux_go bs (bs.drop (i + 1)).toList (i + 1) []
          (bs.length - (i + 1) + 1) false 0 0 cs j0 rfl hfuel rfl rfl
          (by intro c hc; cases hc) hgo
      have hclose := tinyStringScanAux_close_bounds (tinyByteAt bs) bs.length
        (bs.length - (i + 1) + 1) (i + 1) false 0 0 (j0 - 1)
        (cs.any (fun c => decide (0x80 ≤ c))) cs.length mf hscan
      obtain ⟨hlen_ge, hclose_lt⟩ := hclose
      let len := j0 - 1 - (i + 1)
      let bodyRaw := tinyStringBytesFrom (tinyByteAt bs) (i + 1) len
      have hbodyEq : bodyRaw = ((bs.drop (i + 1)).take len).toList := by
        unfold bodyRaw len
        exact tinyStringBytesFrom_tinyByteAt_eq bs (i + 1)
          (j0 - 1 - (i + 1)) (by omega)
      have hbodyLen : bodyRaw.length = len := by
        unfold bodyRaw
        exact tinyStringBytesFrom_length _ _ _
      have hreads : Utf8Reads ((bs.drop (i + 1)).take len) cs := hreads_body
      have hcpMax : ∀ c ∈ cs, c ≤ 0x10FFFF := utf8Reads_cp_le_max hreads
      let ksPos : TinyKeyClientState :=
        { ks with st := { ks.st with
            cur := { ks.st.cur with i := j0 - 1 + 1 } } }
      have hz : j0 - 1 + 1 = j0 := by omega
      have hstepVal : tinyStringStep tinySingletons dictEnv shippedTinyValueOps false ks =
          (if !(cs.any (fun c => decide (0x80 ≤ c))) then
            tinyStringKeyedAsciiStep shippedTinyValueOps.newAscii false bodyRaw len ksPos
          else
            match shippedTinyValueOps.newUnicodeKnown ksPos bodyRaw len cs.length mf with
            | (.ok o, ks'') => (.ok o, ks'')
            | (.error f, ks'') => (.error (.fail f), ks'')) := by
        unfold tinyStringStep tinyStringStepDef
        dsimp only
        rw [hbytes, hn, hi]
        simp only [hscan]
        dsimp only [ksPos, bodyRaw, len]
        simp only [hbytes, hn, hi]
        rfl
      by_cases hany : (cs.any (fun c => decide (0x80 ≤ c))) = true
      · -- non-ASCII branch: newUnicodeKnown
        obtain ⟨c0, hc0, hc0dec⟩ := List.any_eq_true.mp hany
        have hc080 : 0x80 ≤ c0 := of_decide_eq_true hc0dec
        have hmf80 : 0x80 ≤ mf := by
          rcases hmfbound c0 hc0 with h | h <;> omega
        have hle : ∀ c ∈ cs, c ≤ mf := by
          intro c hc; rcases hmfbound c hc with h | h <;> omega
        have hleW : ∀ c ∈ cs, c ≤ unicodeWidthC mf :=
          fun c hc => unicodeWidthC_le_of_le (hle c hc) (hcpMax c hc)
        have hknown := tinyKnownCodePoints_of_utf8Reads hreads hmfbound hany hcpMax
        have hsliceLen2 : ((bs.drop (i + 1)).take len).length = len := by
          rw [ByteString.length_take]
          have hdropLen : (bs.drop (i + 1)).length = bs.length - (i + 1) :=
            ByteString.length_drop bs (i + 1)
          omega
        have hknownB : tinyKnownCodePoints bodyRaw len mf = cs := by
          have hknown' := hknown
          rw [hsliceLen2] at hknown'
          rw [hbodyEq]
          exact hknown'
        have hwidth := unicodeWidthC_gt_7F_of_ge hmf80
        have hokB : tinyKnownCodePointsOkB bodyRaw len cs.length mf = true := by
          unfold tinyKnownCodePointsOkB
          dsimp only
          rw [Bool.and_eq_true_iff]
          constructor
          · rw [hknownB]
            simp
          · rw [hknownB, List.all_eq_true]
            intro c hc
            exact decide_eq_true (hleW c hc)
        have hna : shippedTinyValueOps.newUnicodeKnown ksPos bodyRaw len cs.length mf =
            (.ok (freshObjId ksPos.st.inv),
             { ksPos with st := { ksPos.st with inv :=
                (ksPos.st.inv.alloc (freshObjId ksPos.st.inv)
                  (.str { kind := StrKind.ofMaxChar (unicodeWidthC mf),
                          codePoints := tinyKnownCodePoints bodyRaw len mf })) } }) := by
          unfold shippedTinyValueOps shippedTinyConstructorOps shippedNewUnicodeKnown
          dsimp only
          rw [if_neg hwidth]
          rw [if_pos hokB]
        let st : PyStr :=
          { kind := StrKind.ofMaxChar (unicodeWidthC mf), codePoints := cs }
        let ksOut : TinyKeyClientState :=
          { ks with st := { ks.st with
              cur := { ks.st.cur with i := j0 },
              inv := (ks.st.inv.alloc (freshObjId ks.st.inv) (.str st)) } }
        have hna' : shippedTinyValueOps.newUnicodeKnown ksPos bodyRaw len cs.length mf =
            (.ok (freshObjId ks.st.inv), ksOut) := by
          have hna2 := hna
          rw [hknownB] at hna2
          simpa [ksOut, ksPos, st, hz] using hna2
        have hstep : tinyStringStep tinySingletons dictEnv shippedTinyValueOps false ks =
            (.ok (freshObjId ks.st.inv), ksOut) := by
          rw [hstepVal]
          simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hna']
        have hfull := tinyStringStep_contract (S := tinySingletons) (E := dictEnv)
          (ops := shippedTinyValueOps) shippedTinyValueOps_spec false m0
        have hstepFst : (tinyStringStep tinySingletons dictEnv shippedTinyValueOps
            false ks).1 = .ok (freshObjId ks.st.inv) := by rw [hstep]
        have hpost := (hfull ks hinv hitems herr
          (by rw [hi, hn]; exact hilt) (by rw [hn]; exact hbound)).1
          (freshObjId ks.st.inv) hstepFst
        rw [hstep] at hpost
        obtain ⟨-, -, -, hnOut, hbytesOut, -, -, -, -, -, -, -, -⟩ := hpost
        refine ⟨freshObjId ks.st.inv, ksOut, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tinyValueFuel_string_dispatch hguard hbyte]
          exact hstep
        · rfl
        · show ksOut.st.cur.n = bs.length
          rw [show ksOut.st.cur.n = ks.st.cur.n from hnOut, hn]
        · show ksOut.st.cur.bytes = tinyByteAt bs
          rw [show ksOut.st.cur.bytes = ks.st.cur.bytes from hbytesOut, hbytes]
        · unfold TinyValueDenotes
          refine ParserValueDenotes.string (S := tinySingletons) (m := Mem.empty)
            (st := tinyInvState ksOut.st.inv) (o := freshObjId ks.st.inv)
            (ps := st) (cs := cs) ?_ rfl
          unfold CellIs
          refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
          simpa [ksOut, st, tinyInvState] using heap_lookup_fresh_alloc ks.st.inv (.str st)
      · have hanyF : (cs.any (fun c => decide (0x80 ≤ c))) = false := by
          cases hb : (cs.any (fun c => decide (0x80 ≤ c))) with
          | false => rfl
          | true => exact absurd hb hany
        have hall : ∀ c ∈ cs, c < 0x80 := by
          intro c hc
          have hf := (list_any_false_iff_nat _ cs).mp hanyF c hc
          have hnot : ¬ (0x80 ≤ c) := of_decide_eq_false hf
          omega
        have hascii : cs = ((bs.drop (i + 1)).take len).toList.map UInt8.toNat :=
          utf8Reads_ascii_eq hreads hall
        have hbodyMap : bodyRaw.map UInt8.toNat = cs := by
          rw [hbodyEq, ← hascii]
        have htakeLen : bodyRaw.take len = bodyRaw := by
          apply List.take_of_length_le
          omega
        have hasciiCps : tinyAsciiCodePoints bodyRaw len = cs := by
          unfold tinyAsciiCodePoints
          rw [htakeLen]
          exact hbodyMap
        have hokAscii : tinyAsciiCodePointsOkB bodyRaw len = true := by
          unfold tinyAsciiCodePointsOkB
          rw [Bool.and_eq_true_iff]
          constructor
          · rw [decide_eq_true_eq]
            unfold tinyAsciiCodePoints
            simp [htakeLen, hbodyLen]
          · rw [List.all_eq_true]
            intro b hb
            rw [decide_eq_true_eq]
            rw [htakeLen] at hb
            have hmem : b.toNat ∈ cs := by
              rw [← hbodyMap]
              exact List.mem_map.mpr ⟨b, hb, rfl⟩
            have := hall b.toNat hmem
            omega
        have hna : shippedTinyValueOps.newAscii ksPos bodyRaw len =
            (.ok (freshObjId ksPos.st.inv),
             { ksPos with st := { ksPos.st with inv :=
                (ksPos.st.inv.alloc (freshObjId ksPos.st.inv)
                  (.str { kind := StrKind.ascii,
                          codePoints := tinyAsciiCodePoints bodyRaw len })) } }) := by
          unfold shippedTinyValueOps shippedTinyConstructorOps shippedNewAscii
          dsimp only
          rw [if_pos hokAscii]
        let st : PyStr := { kind := StrKind.ascii, codePoints := cs }
        let ksOut : TinyKeyClientState :=
          { ks with st := { ks.st with
              cur := { ks.st.cur with i := j0 },
              inv := (ks.st.inv.alloc (freshObjId ks.st.inv) (.str st)) } }
        have hna' : shippedTinyValueOps.newAscii ksPos bodyRaw len =
            (.ok (freshObjId ks.st.inv), ksOut) := by
          have hna2 := hna
          rw [hasciiCps] at hna2
          simpa [ksOut, ksPos, st, hz] using hna2
        have hstep : tinyStringStep tinySingletons dictEnv shippedTinyValueOps false ks =
            (.ok (freshObjId ks.st.inv), ksOut) := by
          rw [hstepVal]
          simp only [hanyF, Bool.not_false, ↓reduceIte]
          unfold tinyStringKeyedAsciiStep
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hna']
        have hfull := tinyStringStep_contract (S := tinySingletons) (E := dictEnv)
          (ops := shippedTinyValueOps) shippedTinyValueOps_spec false m0
        have hstepFst : (tinyStringStep tinySingletons dictEnv shippedTinyValueOps
            false ks).1 = .ok (freshObjId ks.st.inv) := by rw [hstep]
        have hpost := (hfull ks hinv hitems herr
          (by rw [hi, hn]; exact hilt) (by rw [hn]; exact hbound)).1
          (freshObjId ks.st.inv) hstepFst
        rw [hstep] at hpost
        obtain ⟨-, -, -, hnOut, hbytesOut, -, -, -, -, -, -, -, -⟩ := hpost
        refine ⟨freshObjId ks.st.inv, ksOut, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tinyValueFuel_string_dispatch hguard hbyte]
          exact hstep
        · rfl
        · show ksOut.st.cur.n = bs.length
          rw [show ksOut.st.cur.n = ks.st.cur.n from hnOut, hn]
        · show ksOut.st.cur.bytes = tinyByteAt bs
          rw [show ksOut.st.cur.bytes = ks.st.cur.bytes from hbytesOut, hbytes]
        · unfold TinyValueDenotes
          refine ParserValueDenotes.string (S := tinySingletons) (m := Mem.empty)
            (st := tinyInvState ksOut.st.inv) (o := freshObjId ks.st.inv)
            (ps := st) (cs := cs) ?_ rfl
          unfold CellIs
          refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
          simpa [ksOut, st, tinyInvState] using heap_lookup_fresh_alloc ks.st.inv (.str st)

/-- Concrete source witness for the discharged ASCII string branch: the
shipped `Tiny.value` on `"a"` returns the constructed string cell at cursor 3
with its `.string [0x61]` denotation. -/
theorem witness_tinyValueFuel_string_ascii :
    let bytes : List UInt8 := [0x22, 0x61, 0x22]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 3 ∧ ks'.st.cur.n = 3 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.string [0x61]) := by
  dsimp only
  let bytes : List UInt8 := [0x22, 0x61, 0x22]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 3 := by decide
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
  have hblen : b.length = 3 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hquote : b[0]? = some 0x22 := by decide +kernel
  have hstr : tinyString b 0 = some (.string [0x61], 3) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hcn, -, hden⟩ :=
    tinyValueFuel_string_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (v := .string [0x61]) (j := 3)
      hkey hitems herr hksn hbytes hksi hbound hquote hstr
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

/-- Concrete source witness for the discharged Unicode string branch: the
shipped `Tiny.value` on `"é"` selects the compact Unicode path and returns its
`.string [0xE9]` denotation at cursor 4. -/
theorem witness_tinyValueFuel_string_unicode :
    let bytes : List UInt8 := [0x22, 0xC3, 0xA9, 0x22]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 4 ∧ ks'.st.cur.n = 4 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.string [0xE9]) := by
  dsimp only
  let bytes : List UInt8 := [0x22, 0xC3, 0xA9, 0x22]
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
  have hblen : b.length = 4 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hquote : b[0]? = some 0x22 := by decide +kernel
  have hstr : tinyString b 0 = some (.string [0xE9], 4) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hcn, -, hden⟩ :=
    tinyValueFuel_string_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (v := .string [0xE9]) (j := 4)
      hkey hitems herr hksn hbytes hksi hbound hquote hstr
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

#print axioms shippedTinyValueOps_spec
#print axioms tinyValueFuel_literal_branch
#print axioms tinyValueFuel_string_branch
#print axioms witness_tinyValueFuel_string_ascii
#print axioms witness_tinyValueFuel_string_unicode
#print axioms TinyValueFuelValueSpec_of_branches
#print axioms TinyValueFuelValueSpec_of_remainingBranches
#print axioms witness_tinyValueFuel_literal_true
#print axioms tinyValueFuel_array_empty_branch
#print axioms tinyValueFuel_object_empty_branch
#print axioms witness_tinyValueFuel_empty_array
#print axioms witness_tinyValueFuel_empty_object
#print axioms Zjson.ParserProof.FusedRefinement.tinyNumberDigitLoop_scanMantGo
#print axioms Zjson.ParserProof.FusedRefinement.tinyNumberDigitLoop_scanFracGo
#print axioms Zjson.ParserProof.FusedRefinement.tinyNumberExpLoop_scanExpGo
#print axioms Zjson.ParserProof.FusedRefinement.scanMantGo_eq_takeWhile
#print axioms Zjson.ParserProof.FusedRefinement.scanFracGo_eq_takeWhile
#print axioms Zjson.ParserProof.FusedRefinement.scanExpGo_big_mono
#print axioms Zjson.ParserProof.FusedRefinement.decimalDigitsValueAux_eq_foldl
#print axioms Zjson.ParserProof.FusedRefinement.decimalDigitsValue_eq_foldl

end Zjson.ParserProof.FusedRefinement
