/-
Executable semantics, fault behavior, operational reductions, and concrete
witnesses for the Z0 memory builtins `@memset`, `@memcpy`, open slices, and
fixed-array field slices.
-/

import Zjson.Theory.ZigSubset.Semantics
import Zjson.Semantics.Model.Store

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset

open Zjson.Core (SliceDesc PtrDesc AllocId)
open Zjson.Semantics.Model

/-! ## Heap, allocation, and helper facts -/

private theorem heap_lookup_setAlloc_same (h : Heap) (id : AllocId) (a : Alloc) :
    (h.setAlloc id a).lookup id = some a := by
  simp [Heap.setAlloc, Heap.lookup]

private theorem heap_byte?_setAlloc_same (h : Heap) (id : AllocId) (a : Alloc)
    (i : Nat) :
    (h.setAlloc id a).byte? id i =
      if a.inBounds i then some (a.bytes i) else none := by
  simp [Heap.byte?, Heap.lookup, Heap.setAlloc]

private theorem heap_byte?_setAlloc_of_ne (h : Heap) (id id' : AllocId)
    (a : Alloc) (i : Nat) (hne : id' ≠ id) :
    (h.setAlloc id a).byte? id' i = h.byte? id' i := by
  simp [Heap.byte?, Heap.lookup, Heap.setAlloc, hne]

private theorem heap_byte?_eq_of_lookup (h : Heap) (id : AllocId) (a : Alloc)
    (i : Nat) (hlook : h.lookup id = some a) :
    h.byte? id i = if a.inBounds i then some (a.bytes i) else none := by
  simp [Heap.byte?, hlook]

private theorem heap_initialized_setAlloc_same (h : Heap) (id : AllocId)
    (a : Alloc) (i : Nat) :
    Heap.initialized (h.setAlloc id a) id i = a.readable i := by
  simp [Heap.initialized, Heap.lookup, Heap.setAlloc]

private theorem heap_initialized_setAlloc_of_ne (h : Heap) (id id' : AllocId)
    (a : Alloc) (i : Nat) (hne : id' ≠ id) :
    Heap.initialized (h.setAlloc id a) id' i = Heap.initialized h id' i := by
  simp [Heap.initialized, Heap.lookup, Heap.setAlloc, hne]

private theorem heap_initialized_eq_of_lookup (h : Heap) (id : AllocId)
    (a : Alloc) (i : Nat) (hlook : h.lookup id = some a) :
    Heap.initialized h id i = a.readable i := by
  simp [Heap.initialized, hlook]

private theorem boundsFault?_eq_none {s : Slice} {h : Heap}
    (hb : s.boundsFault? h = none) :
    ∃ a, h.lookup s.alloc = some a ∧ s.stop ≤ a.extent := by
  unfold Slice.boundsFault? at hb
  cases hlook : h.lookup s.alloc with
  | none => simp [hlook] at hb
  | some a =>
      refine ⟨a, rfl, ?_⟩
      by_cases hle : s.stop ≤ a.extent
      · exact hle
      · simp [hlook, hle] at hb

private theorem fillAlloc_extent (a : Alloc) (base len n sz : Nat) :
    (SliceOps.fillAlloc a base len n sz).extent = a.extent := rfl

private theorem copyAlloc_extent (da sa : Alloc) (dstBase srcBase len : Nat) :
    (SliceOps.copyAlloc da sa dstBase srcBase len).extent = da.extent := rfl

private theorem fillAlloc_bytes_in (a : Alloc) (base len n sz x : Nat)
    (hx : base ≤ x ∧ x < base + len) :
    (SliceOps.fillAlloc a base len n sz).bytes x =
      UInt8.ofNat (Nat.shiftRight n (8 * ((x - base) % sz))) := by
  simp [SliceOps.fillAlloc, hx]

private theorem fillAlloc_bytes_out (a : Alloc) (base len n sz x : Nat)
    (hx : ¬ (base ≤ x ∧ x < base + len)) :
    (SliceOps.fillAlloc a base len n sz).bytes x = a.bytes x := by
  simp [SliceOps.fillAlloc, hx]

private theorem fillAlloc_init_in (a : Alloc) (base len n sz x : Nat)
    (hx : base ≤ x ∧ x < base + len) :
    (SliceOps.fillAlloc a base len n sz).init x = true := by
  simp [SliceOps.fillAlloc, hx]

private theorem fillAlloc_init_out (a : Alloc) (base len n sz x : Nat)
    (hx : ¬ (base ≤ x ∧ x < base + len)) :
    (SliceOps.fillAlloc a base len n sz).init x = a.init x := by
  simp [SliceOps.fillAlloc, hx]

private theorem copyAlloc_bytes_in (da sa : Alloc) (dstBase srcBase len x : Nat)
    (hx : dstBase ≤ x ∧ x < dstBase + len) :
    (SliceOps.copyAlloc da sa dstBase srcBase len).bytes x =
      sa.bytes (srcBase + (x - dstBase)) := by
  simp [SliceOps.copyAlloc, hx]

private theorem copyAlloc_bytes_out (da sa : Alloc) (dstBase srcBase len x : Nat)
    (hx : ¬ (dstBase ≤ x ∧ x < dstBase + len)) :
    (SliceOps.copyAlloc da sa dstBase srcBase len).bytes x = da.bytes x := by
  simp [SliceOps.copyAlloc, hx]

private theorem copyAlloc_init_in (da sa : Alloc) (dstBase srcBase len x : Nat)
    (hx : dstBase ≤ x ∧ x < dstBase + len) :
    (SliceOps.copyAlloc da sa dstBase srcBase len).init x = true := by
  simp [SliceOps.copyAlloc, hx]

private theorem copyAlloc_init_out (da sa : Alloc) (dstBase srcBase len x : Nat)
    (hx : ¬ (dstBase ≤ x ∧ x < dstBase + len)) :
    (SliceOps.copyAlloc da sa dstBase srcBase len).init x = da.init x := by
  simp [SliceOps.copyAlloc, hx]

private theorem mod_mul_add (i j sz : Nat) (hj : j < sz) :
    (i * sz + j) % sz = j := by
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt hj]

/-- `Ptr.uninit?` reports no fault exactly when every byte of the range is
readable. -/
theorem ptrUninit?_eq_none_iff (a : Alloc) (base n : Nat) :
    Ptr.uninit? a base n = none ↔
      ∀ k, k < n → a.readable (base + k) = true := by
  induction n with
  | zero => simp [Ptr.uninit?]
  | succ n ih =>
      have hstep : Ptr.uninit? a base (n + 1) =
          if a.readable (base + n) then Ptr.uninit? a base n
          else some .uninitializedRead := by
        simp [Ptr.uninit?]
      rw [hstep]
      by_cases hr : a.readable (base + n) = true
      · simp only [hr, ite_true]
        rw [ih]
        constructor
        · intro h k hk
          by_cases hkn : k < n
          · exact h k hkn
          · have hkeq : k = n := by omega
            subst hkeq
            exact hr
        · intro h k hk
          exact h k (by omega)
      · have hrf : a.readable (base + n) = false := by
          cases hv : a.readable (base + n) <;> simp_all
        simp only [hrf, ite_false]
        constructor
        · intro h
          simp at h
        · intro h
          have hk := h n (by omega)
          rw [hrf] at hk
          simp at hk

private theorem ptrUninit?_fail_of_false (a : Alloc) (base n k : Nat)
    (hk : k < n) (h : a.readable (base + k) = false) :
    Ptr.uninit? a base n = some .uninitializedRead := by
  induction n with
  | zero => omega
  | succ n ih =>
      have hstep : Ptr.uninit? a base (n + 1) =
          if a.readable (base + n) then Ptr.uninit? a base n
          else some .uninitializedRead := by
        simp [Ptr.uninit?]
      rw [hstep]
      by_cases hn : a.readable (base + n) = true
      · simp only [hn, ite_true]
        have hk' : k < n := by
          by_cases hlt : k < n
          · exact hlt
          · have hkn : k = n := by omega
            subst hkn
            rw [h] at hn
            simp at hn
        exact ih hk'
      · have hnf : a.readable (base + n) = false := by
          cases hv : a.readable (base + n) <;> simp_all
        simp [hnf]

/-- Under in-bounds and in-range hypotheses, `Slice.readableAt` holds exactly
when the slice's allocation has an initialized byte at the offset. -/
theorem readableAt_iff {s : Slice} {h : Heap} {k : Nat}
    (hb : s.boundsFault? h = none) (hk : k < s.length) :
    s.readableAt h k = true ↔
      ∃ a, h.lookup s.alloc = some a ∧
        a.init (s.offset + k) = true := by
  unfold Slice.readableAt Slice.readFault?
  rw [hb]
  simp only [hk, ite_true]
  cases hlook : h.lookup s.alloc with
  | none => simp [hlook]
  | some a =>
      by_cases hi : a.init (s.offset + k) = true
      · simp [hlook, hi]
      · have hif : a.init (s.offset + k) = false := by
          cases hv : a.init (s.offset + k) <;> simp_all
        simp [hlook, hif]

/-! ## C1: `SliceOps.memset?` -/

namespace SliceOps

theorem memset?_spec
    (s : Slice) (elem : Ty) (h : Heap) (v : Val)
    {sz n m : Nat}
    (hbound : s.boundsFault? h = none)
    (hwrit : s.writable = true)
    (hsz : elem.byteSize? = some sz) (hsz0 : 0 < sz)
    (hdiv : s.length % sz = 0)
    (hv : v.asNat? = some n)
    (hm : elem.maxValue? = some m) (hle : n ≤ m) :
    ∃ h', SliceOps.memset? s elem h v = .ok h' ∧
      HeapFrame h h'
        (fun id off => id = s.alloc ∧ s.offset ≤ off ∧
          off < s.offset + s.length) ∧
      (∀ k, k < s.length →
        Heap.initialized h' s.alloc (s.offset + k) = true) ∧
      (∀ i j, i < s.length / sz → j < sz →
        h'.byte? s.alloc (s.offset + i * sz + j) =
          some (UInt8.ofNat (Nat.shiftRight n (8 * j)))) := by
  obtain ⟨a, hlook, hstop⟩ := boundsFault?_eq_none hbound
  unfold Slice.stop at hstop
  refine ⟨h.setAlloc s.alloc
      (SliceOps.fillAlloc a s.offset s.length n sz), ?_, ?_, ?_, ?_⟩
  · simp [SliceOps.memset?, hbound, hwrit, hsz, hm, hv, hlook, hsz0,
      hdiv, hle, decide_eq_true_eq]
  · constructor
    · intro id off hnot
      by_cases hid : id = s.alloc
      · subst hid
        by_cases hoff : s.offset ≤ off ∧ off < s.offset + s.length
        · exact absurd ⟨rfl, hoff.1, hoff.2⟩ hnot
        · rw [heap_byte?_setAlloc_same,
            heap_byte?_eq_of_lookup h s.alloc a off hlook]
          have hinb : (SliceOps.fillAlloc a s.offset s.length n sz).inBounds off =
              a.inBounds off := rfl
          rw [hinb, fillAlloc_bytes_out a s.offset s.length n sz off hoff]
      · rw [heap_byte?_setAlloc_of_ne h s.alloc id _ off hid]
    · intro id off hnot
      by_cases hid : id = s.alloc
      · subst hid
        by_cases hoff : s.offset ≤ off ∧ off < s.offset + s.length
        · exact absurd ⟨rfl, hoff.1, hoff.2⟩ hnot
        · rw [heap_initialized_setAlloc_same,
            heap_initialized_eq_of_lookup h s.alloc a off hlook]
          have hinitOut : (SliceOps.fillAlloc a s.offset s.length n sz).init off =
              a.init off := fillAlloc_init_out a s.offset s.length n sz off hoff
          simp [Alloc.readable, Alloc.inBounds, hinitOut, fillAlloc_extent]
          rfl
      · rw [heap_initialized_setAlloc_of_ne h s.alloc id _ off hid]
  · intro k hk
    rw [heap_initialized_setAlloc_same]
    have hx : s.offset ≤ s.offset + k ∧
        s.offset + k < s.offset + s.length := by
      constructor <;> omega
    have hin : s.offset + k < a.extent := by omega
    have hinb : (SliceOps.fillAlloc a s.offset s.length n sz).inBounds
        (s.offset + k) = true := by
      simp [Alloc.inBounds, SliceOps.fillAlloc, hin]
    have hinit : (SliceOps.fillAlloc a s.offset s.length n sz).init
        (s.offset + k) = true :=
      fillAlloc_init_in a s.offset s.length n sz (s.offset + k) hx
    simp [Alloc.readable, hinb, hinit]
  · intro i j hi hj
    have hi1 : i + 1 ≤ s.length / sz := by omega
    have hmul : (i + 1) * sz ≤ (s.length / sz) * sz :=
      Nat.mul_le_mul_right sz hi1
    have hdivs : (s.length / sz) * sz = s.length :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
    have hstep : (i + 1) * sz = i * sz + sz := by
      rw [Nat.add_mul, Nat.one_mul]
    have hlt : i * sz + j < s.length := by
      rw [hdivs, hstep] at hmul
      omega
    have hx : s.offset ≤ s.offset + i * sz + j ∧
        s.offset + i * sz + j < s.offset + s.length := by
      constructor <;> omega
    have hin : s.offset + i * sz + j < a.extent := by omega
    rw [heap_byte?_setAlloc_same]
    have hinb : (SliceOps.fillAlloc a s.offset s.length n sz).inBounds
        (s.offset + i * sz + j) = true := by
      simp [Alloc.inBounds, SliceOps.fillAlloc, hin]
    simp only [hinb, ite_true]
    rw [fillAlloc_bytes_in a s.offset s.length n sz
      (s.offset + i * sz + j) hx]
    have hsub : s.offset + i * sz + j - s.offset = i * sz + j := by omega
    rw [hsub, mod_mul_add i j sz hj]

theorem memset?_bounds_fault
    {s : Slice} {elem : Ty} {h : Heap} {v : Val} {f : MemFault}
    (hbf : s.boundsFault? h = some f) :
    SliceOps.memset? s elem h v = .error (.mem f) := by
  simp [SliceOps.memset?, hbf]

theorem memset?_readOnly_fault
    {s : Slice} {elem : Ty} {h : Heap} {v : Val}
    (hb : s.boundsFault? h = none) (hro : s.writable = false) :
    SliceOps.memset? s elem h v = .error (.mem .readOnlyWrite) := by
  simp [SliceOps.memset?, hb, hro]

theorem memset?_unsupported_fault
    {s : Slice} {elem : Ty} {h : Heap} {v : Val}
    (hb : s.boundsFault? h = none) (hw : s.writable = true)
    (hbad : ¬ (∃ sz m n, elem.byteSize? = some sz ∧ 0 < sz ∧
      s.length % sz = 0 ∧ elem.maxValue? = some m ∧
      v.asNat? = some n ∧ n ≤ m)) :
    SliceOps.memset? s elem h v = .error .unsupportedLayout := by
  unfold SliceOps.memset?
  rw [hb]
  simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false]
  cases hs : elem.byteSize? with
  | none => rfl
  | some sz =>
      cases hm : elem.maxValue? with
      | none => rfl
      | some m =>
          cases hv : v.asNat? with
          | none => rfl
          | some n =>
              have hcond : ¬ (0 < sz ∧ s.length % sz = 0 ∧ n ≤ m) := by
                intro hc
                exact hbad ⟨sz, m, n, hs, hc.1, hc.2.1, hm, hv, hc.2.2⟩
              simp [hcond, decide_eq_false hcond]

end SliceOps

/-! ## C2: `SliceOps.memcpy?` -/

namespace SliceOps

theorem memcpy?_spec
    (dst src : Slice) (elem : Ty) (h : Heap)
    {sz : Nat}
    (hbd : dst.boundsFault? h = none)
    (hbs : src.boundsFault? h = none)
    (hwd : dst.writable = true)
    (hlen : dst.length = src.length)
    (hdisj : Slice.disjoint dst src = true)
    (hsz : elem.byteSize? = some sz) (hsz0 : 0 < sz)
    (hdiv : dst.length % sz = 0)
    (hread : ∀ k, k < src.length → src.readableAt h k = true) :
    ∃ h', SliceOps.memcpy? dst src elem h = .ok h' ∧
      HeapFrame h h'
        (fun id off => id = dst.alloc ∧ dst.offset ≤ off ∧
          off < dst.offset + dst.length) ∧
      (∀ k, k < dst.length →
        h'.byte? dst.alloc (dst.offset + k) =
          h.byte? src.alloc (src.offset + k) ∧
        Heap.initialized h' dst.alloc (dst.offset + k) = true) := by
  obtain ⟨da, hdaLook, hdaStop⟩ := boundsFault?_eq_none hbd
  obtain ⟨sa, hsaLook, hsaStop⟩ := boundsFault?_eq_none hbs
  unfold Slice.stop at hdaStop hsaStop
  have huninit : Ptr.uninit? sa src.offset src.length = none := by
    rw [ptrUninit?_eq_none_iff]
    intro k hk
    have hreadk := hread k hk
    obtain ⟨a, haLook, haInit⟩ := (readableAt_iff hbs hk).mp hreadk
    have hsaEq : a = sa := by
      rw [hsaLook] at haLook
      exact (Option.some.inj haLook).symm
    rw [hsaEq] at haInit
    have hin : src.offset + k < sa.extent := by omega
    simp [Alloc.readable, Alloc.inBounds, hin, haInit]
  have hdiv' : src.length % sz = 0 := by
    rw [← hlen]
    exact hdiv
  refine ⟨h.setAlloc dst.alloc
      (SliceOps.copyAlloc da sa dst.offset src.offset src.length), ?_, ?_, ?_⟩
  · simp [SliceOps.memcpy?, hbd, hbs, hwd, hlen, hdisj, hsz, hsz0, hdiv',
      hsaLook, huninit, hdaLook]
  · constructor
    · intro id off hnot
      by_cases hid : id = dst.alloc
      · subst hid
        by_cases hoff : dst.offset ≤ off ∧ off < dst.offset + dst.length
        · exact absurd ⟨rfl, hoff.1, hoff.2⟩ hnot
        · rw [heap_byte?_setAlloc_same,
            heap_byte?_eq_of_lookup h dst.alloc da off hdaLook]
          have hout : ¬ (dst.offset ≤ off ∧
              off < dst.offset + src.length) := by
            rintro ⟨h1, h2⟩
            exact hoff ⟨h1, by omega⟩
          have hinb : (SliceOps.copyAlloc da sa dst.offset src.offset
              src.length).inBounds off = da.inBounds off := rfl
          rw [hinb, copyAlloc_bytes_out da sa dst.offset src.offset
            src.length off hout]
      · rw [heap_byte?_setAlloc_of_ne h dst.alloc id _ off hid]
    · intro id off hnot
      by_cases hid : id = dst.alloc
      · subst hid
        by_cases hoff : dst.offset ≤ off ∧ off < dst.offset + dst.length
        · exact absurd ⟨rfl, hoff.1, hoff.2⟩ hnot
        · rw [heap_initialized_setAlloc_same,
            heap_initialized_eq_of_lookup h dst.alloc da off hdaLook]
          have hout : ¬ (dst.offset ≤ off ∧
              off < dst.offset + src.length) := by
            rintro ⟨h1, h2⟩
            exact hoff ⟨h1, by omega⟩
          have hinitOut : (SliceOps.copyAlloc da sa dst.offset src.offset
              src.length).init off = da.init off :=
            copyAlloc_init_out da sa dst.offset src.offset src.length off hout
          simp [Alloc.readable, Alloc.inBounds, hinitOut, copyAlloc_extent]
          rfl
      · rw [heap_initialized_setAlloc_of_ne h dst.alloc id _ off hid]
  · intro k hk
    constructor
    · rw [heap_byte?_setAlloc_same,
        heap_byte?_eq_of_lookup h src.alloc sa (src.offset + k) hsaLook]
      have hinDst : dst.offset + k < da.extent := by omega
      have hinSrc : src.offset + k < sa.extent := by omega
      have hinRange : dst.offset ≤ dst.offset + k ∧
          dst.offset + k < dst.offset + src.length := by
        constructor <;> omega
      have hinbDst : (SliceOps.copyAlloc da sa dst.offset src.offset
          src.length).inBounds (dst.offset + k) = true := by
        simp [Alloc.inBounds, SliceOps.copyAlloc, hinDst]
      have hinbSrc : sa.inBounds (src.offset + k) = true := by
        simp [Alloc.inBounds, hinSrc]
      simp only [hinbDst, hinbSrc, ite_true]
      rw [copyAlloc_bytes_in da sa dst.offset src.offset src.length
        (dst.offset + k) hinRange]
      have hsub : dst.offset + k - dst.offset = k := by omega
      rw [hsub]
    · rw [heap_initialized_setAlloc_same]
      have hinDst : dst.offset + k < da.extent := by omega
      have hinRange : dst.offset ≤ dst.offset + k ∧
          dst.offset + k < dst.offset + src.length := by
        constructor <;> omega
      have hinb : (SliceOps.copyAlloc da sa dst.offset src.offset
          src.length).inBounds (dst.offset + k) = true := by
        simp [Alloc.inBounds, SliceOps.copyAlloc, hinDst]
      have hinit : (SliceOps.copyAlloc da sa dst.offset src.offset
          src.length).init (dst.offset + k) = true :=
        copyAlloc_init_in da sa dst.offset src.offset src.length
          (dst.offset + k) hinRange
      simp [Alloc.readable, hinb, hinit]

theorem memcpy?_lengthMismatch
    {dst src : Slice} {elem : Ty} {h : Heap}
    (hbd : dst.boundsFault? h = none) (hbs : src.boundsFault? h = none)
    (hw : dst.writable = true) (hneq : dst.length ≠ src.length) :
    SliceOps.memcpy? dst src elem h = .error .lengthMismatch := by
  simp [SliceOps.memcpy?, hbd, hbs, hw, hneq]

theorem memcpy?_overlap
    {dst src : Slice} {elem : Ty} {h : Heap}
    (hbd : dst.boundsFault? h = none) (hbs : src.boundsFault? h = none)
    (hw : dst.writable = true) (hlen : dst.length = src.length)
    (hov : Slice.disjoint dst src = false) :
    SliceOps.memcpy? dst src elem h = .error .overlap := by
  simp [SliceOps.memcpy?, hbd, hbs, hw, hlen, hov]

theorem memcpy?_readOnly_fault
    {dst src : Slice} {elem : Ty} {h : Heap}
    (hbd : dst.boundsFault? h = none) (hbs : src.boundsFault? h = none)
    (hro : dst.writable = false) :
    SliceOps.memcpy? dst src elem h = .error (.mem .readOnlyWrite) := by
  simp [SliceOps.memcpy?, hbd, hbs, hro]

theorem memcpy?_uninitialized_fault
    {dst src : Slice} {elem : Ty} {h : Heap}
    {sz : Nat}
    (hbd : dst.boundsFault? h = none) (hbs : src.boundsFault? h = none)
    (hw : dst.writable = true) (hlen : dst.length = src.length)
    (hdisj : Slice.disjoint dst src = true)
    (hsz : elem.byteSize? = some sz) (hsz0 : 0 < sz)
    (hdiv : dst.length % sz = 0)
    (hbad : ∃ k, k < src.length ∧ src.readableAt h k = false) :
    ∃ k, k < src.length ∧
      SliceOps.memcpy? dst src elem h = .error (.mem .uninitializedRead) := by
  obtain ⟨k, hk, hreadFalse⟩ := hbad
  obtain ⟨sa, hsaLook, hsaStop⟩ := boundsFault?_eq_none hbs
  unfold Slice.stop at hsaStop
  have hinitNot : ¬ sa.init (src.offset + k) = true := by
    intro hinit
    have hsome : ∃ a, h.lookup src.alloc = some a ∧
        a.init (src.offset + k) = true := ⟨sa, hsaLook, hinit⟩
    have hr : src.readableAt h k = true := (readableAt_iff hbs hk).mpr hsome
    rw [hreadFalse] at hr
    exact Bool.false_ne_true hr
  have hinitFalse : sa.init (src.offset + k) = false := by
    cases hv : sa.init (src.offset + k) <;> simp_all
  have hin : src.offset + k < sa.extent := by omega
  have hreadableFalse : sa.readable (src.offset + k) = false := by
    simp [Alloc.readable, Alloc.inBounds, hin, hinitFalse]
  have huninit : Ptr.uninit? sa src.offset src.length =
      some .uninitializedRead :=
    ptrUninit?_fail_of_false sa src.offset src.length k hk hreadableFalse
  have hdiv' : src.length % sz = 0 := by
    rw [← hlen]
    exact hdiv
  refine ⟨k, hk, ?_⟩
  simp [SliceOps.memcpy?, hbd, hbs, hw, hlen, hdisj, hsz, hsz0, hdiv',
    hsaLook, huninit]

end SliceOps

end Zjson.Theory.ZigSubset

/-! ## C3: operational reductions -/

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Core (SliceDesc PtrDesc)
open Zjson.Semantics.Model

theorem runTask_expr_memset
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (s : Span) (d v : Expr)
    (sd : SliceDesc) (elem : Ty) (vv : Val)
    (hd : runTask p o fuel (.expr st d) =
      .ev (.ok (.slice sd elem) st1))
    (hv : runTask p o fuel (.expr st1 v) =
      .ev (.ok vv st2)) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s Ty.unit .memset [d, v])) =
      match liftAccessExcept (SliceOps.memset? sd elem st2.heap vv) with
      | .ok h' => .ev (.ok (.scalar .unit) { st2 with heap := h' })
      | .error f => .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hd, hv] <;> rfl

theorem runTask_expr_memcpy
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (s : Span) (d src : Expr)
    (dd ds : SliceDesc) (de se : Ty)
    (hd : runTask p o fuel (.expr st d) =
      .ev (.ok (.slice dd de) st1))
    (hs : runTask p o fuel (.expr st1 src) =
      .ev (.ok (.slice ds se) st2))
    (heq : de = se) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s Ty.unit .memcpy [d, src])) =
      match liftAccessExcept (SliceOps.memcpy? dd ds de st2.heap) with
      | .ok h' => .ev (.ok (.scalar .unit) { st2 with heap := h' })
      | .error f => .ev (.fault f) := by
  subst heq
  have hbeq : (de == de) = true := by
    change Ty.eq de de = true
    exact Ty.eq_refl de
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hd, hs, hbeq] <;> rfl

theorem runTask_expr_subslice_manyPtr
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 st3 : State) (s : Span) (ty : Ty) (e lo hi : Expr)
    (d : PtrDesc) (elem : Ty) (vl vh : Val) (l hgt : Nat)
    (he : runTask p o fuel (.expr st e) =
      .ev (.ok (.manyPtr d elem) st1))
    (hlo : runTask p o fuel (.expr st1 lo) = .ev (.ok vl st2))
    (hhi : runTask p o fuel (.expr st2 hi) = .ev (.ok vh st3))
    (hvl : vl.asNat? = some l) (hvh : vh.asNat? = some hgt) :
    runTask p o (fuel + 1) (.expr st (.subslice s ty e lo hi)) =
      match PtrOps.subslice? d elem l hgt with
      | .ok sd => .ev (.ok (.slice sd elem) st3)
      | .error f => .ev (.fault (liftAccess f)) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hlo, hhi, hvl, hvh]
  cases PtrOps.subslice? d elem l hgt <;> simp <;> rfl

theorem runTask_expr_sliceToEnd
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (s : Span) (ty : Ty) (base lo : Expr)
    (d : SliceDesc) (elem : Ty) (vl : Val) (l : Nat)
    (he : runTask p o fuel (.expr st base) =
      .ev (.ok (.slice d elem) st1))
    (hlo : runTask p o fuel (.expr st1 lo) = .ev (.ok vl st2))
    (hl : vl.asNat? = some l) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s ty .sliceToEnd [base, lo])) =
      match elem.byteSize? with
      | some sz =>
          match Slice.subslice? d (l * sz) d.length with
          | .ok d' => .ev (.ok (.slice d' elem) st2)
          | .error f => .ev (.fault (.mem f))
      | none => .ev (.fault .unsupportedLayout) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hlo, hl] <;> rfl

theorem runTask_expr_fieldSlice_open
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 : State) (s : Span) (ty : Ty) (base lo : Expr)
    (field : String) (d : PtrDesc) (elemTy : Ty) (vl : Val) (l : Nat)
    (he : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elemTy) st1))
    (hlo : runTask p o fuel (.expr st1 lo) = .ev (.ok vl st2))
    (hl : vl.asNat? = some l) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s ty (.fieldSlice field) [base, lo])) =
      match evalFieldSlice p d elemTy field ty l none with
      | .ok v => .ev (.ok v st2)
      | .error f => .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hlo, hl] <;> rfl

theorem runTask_expr_fieldSlice_closed
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 st2 st3 : State) (s : Span) (ty : Ty)
    (base lo hi : Expr) (field : String)
    (d : PtrDesc) (elemTy : Ty) (vl vh : Val) (l hgt : Nat)
    (he : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elemTy) st1))
    (hlo : runTask p o fuel (.expr st1 lo) = .ev (.ok vl st2))
    (hhi : runTask p o fuel (.expr st2 hi) = .ev (.ok vh st3))
    (hvl : vl.asNat? = some l) (hvh : vh.asNat? = some hgt) :
    runTask p o (fuel + 1)
        (.expr st (.builtin s ty (.fieldSlice field) [base, lo, hi])) =
      match evalFieldSlice p d elemTy field ty l (some hgt) with
      | .ok v => .ev (.ok v st3)
      | .error f => .ev (.fault f) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hlo, hhi, hvl, hvh] <;> rfl

/-! ## Concrete non-vacuity witnesses -/

private def memZeroAlloc : Alloc :=
  { extent := 4, bytes := fun i => if i < 4 then (0xAA : UInt8) else 0,
    init := fun _ => false }

private def memZeroHeap : Heap := Heap.empty.setAlloc 0 memZeroAlloc

private def memZeroSlice : Slice := ⟨0, 0, 3, .writable⟩

private def memZeroOut : Heap :=
  memZeroHeap.setAlloc 0 (SliceOps.fillAlloc memZeroAlloc 0 3 0 1)

theorem witness_memset_zero :
    SliceOps.memset? memZeroSlice Ty.u8 memZeroHeap
        (.scalar (.int false 8 0)) = .ok memZeroOut ∧
      memZeroOut.byte? 0 0 = some 0 ∧
      memZeroOut.byte? 0 1 = some 0 ∧
      memZeroOut.byte? 0 2 = some 0 ∧
      memZeroOut.byte? 0 3 = some 0xAA ∧
      Heap.initialized memZeroOut 0 0 = true ∧
      Heap.initialized memZeroOut 0 1 = true ∧
      Heap.initialized memZeroOut 0 2 = true ∧
      Heap.initialized memZeroOut 0 3 = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  rfl

private def memZeroReadOnlySlice : Slice := ⟨0, 0, 3, .readOnly⟩

theorem witness_memset_readOnly :
    SliceOps.memset? memZeroReadOnlySlice Ty.u8 memZeroHeap
        (.scalar (.int false 8 0)) = .error (.mem .readOnlyWrite) := by
  rfl

private def memZeroOutOfBoundsSlice : Slice := ⟨0, 2, 3, .writable⟩

theorem witness_memset_outOfBounds :
    SliceOps.memset? memZeroOutOfBoundsSlice Ty.u8 memZeroHeap
        (.scalar (.int false 8 0)) = .error (.mem .outOfBounds) := by
  rfl

private def memcpyDstAlloc : Alloc :=
  { extent := 6, bytes := fun i => if i < 6 then (0xAA : UInt8) else 0,
    init := fun _ => false }

private def memcpySrcAlloc : Alloc :=
  { extent := 4,
    bytes := fun i => if i = 0 then 1 else if i = 1 then 2
      else if i = 2 then 3 else if i = 3 then 4 else 0,
    init := fun i => decide (i < 4) }

private def memcpyHeap : Heap :=
  (Heap.empty.setAlloc 0 memcpyDstAlloc).setAlloc 1 memcpySrcAlloc

private def memcpyDstSlice : Slice := ⟨0, 1, 4, .writable⟩

private def memcpySrcSlice : Slice := ⟨1, 0, 4, .readOnly⟩

private def memcpyOut : Heap :=
  memcpyHeap.setAlloc 0
    (SliceOps.copyAlloc memcpyDstAlloc memcpySrcAlloc 1 0 4)

theorem witness_memcpy_copy :
    SliceOps.memcpy? memcpyDstSlice memcpySrcSlice Ty.u8 memcpyHeap =
        .ok memcpyOut ∧
      memcpyOut.byte? 0 0 = some 0xAA ∧
      memcpyOut.byte? 0 1 = some 1 ∧
      memcpyOut.byte? 0 2 = some 2 ∧
      memcpyOut.byte? 0 3 = some 3 ∧
      memcpyOut.byte? 0 4 = some 4 ∧
      memcpyOut.byte? 0 5 = some 0xAA ∧
      Heap.initialized memcpyOut 0 1 = true ∧
      Heap.initialized memcpyOut 0 4 = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  rfl

private def memcpyOverlapDst : Slice := ⟨0, 0, 4, .writable⟩
private def memcpyOverlapSrc : Slice := ⟨0, 2, 4, .readOnly⟩

private def memcpyOverlapHeap : Heap :=
  (Heap.empty.setAlloc 0
    { extent := 8, bytes := fun _ => 0, init := fun _ => true }).setAlloc 1
    { extent := 8, bytes := fun _ => 0, init := fun _ => true }

theorem witness_memcpy_overlap :
    SliceOps.memcpy? memcpyOverlapDst memcpyOverlapSrc Ty.u8
        memcpyOverlapHeap = .error .overlap := by
  rfl

private def memcpyShortDst : Slice := ⟨0, 1, 4, .writable⟩
private def memcpyShortSrc : Slice := ⟨1, 0, 3, .readOnly⟩

theorem witness_memcpy_lengthMismatch :
    SliceOps.memcpy? memcpyShortDst memcpyShortSrc Ty.u8 memcpyHeap =
        .error .lengthMismatch := by
  rfl

private def memcpyUninitSrcAlloc : Alloc :=
  { extent := 4,
    bytes := fun i => if i = 0 then 1 else if i = 1 then 2
      else if i = 2 then 3 else if i = 3 then 4 else 0,
    init := fun i => decide (i < 3) }

private def memcpyUninitHeap : Heap :=
  (Heap.empty.setAlloc 0 memcpyDstAlloc).setAlloc 1 memcpyUninitSrcAlloc

theorem witness_memcpy_uninitialized :
    SliceOps.memcpy? memcpyDstSlice memcpySrcSlice Ty.u8
        memcpyUninitHeap = .error (.mem .uninitializedRead) := by
  rfl

#print axioms SliceOps.memset?_spec
#print axioms SliceOps.memset?_bounds_fault
#print axioms SliceOps.memset?_readOnly_fault
#print axioms SliceOps.memset?_unsupported_fault
#print axioms SliceOps.memcpy?_spec
#print axioms SliceOps.memcpy?_lengthMismatch
#print axioms SliceOps.memcpy?_overlap
#print axioms SliceOps.memcpy?_readOnly_fault
#print axioms SliceOps.memcpy?_uninitialized_fault
#print axioms runTask_expr_memset
#print axioms runTask_expr_memcpy
#print axioms runTask_expr_subslice_manyPtr
#print axioms runTask_expr_sliceToEnd
#print axioms runTask_expr_fieldSlice_open
#print axioms runTask_expr_fieldSlice_closed
#print axioms witness_memset_zero
#print axioms witness_memset_readOnly
#print axioms witness_memset_outOfBounds
#print axioms witness_memcpy_copy
#print axioms witness_memcpy_overlap
#print axioms witness_memcpy_lengthMismatch
#print axioms witness_memcpy_uninitialized

end Zjson.Theory.ZigSubset.SourceClosure
