/-
# Byte-store and pointer-read facts shared by the writer and entry proofs

The store-loop inductions, byte writes, allocation lookups and pointer-read
facts below were duplicated in `Zjson/Writer/PushRecProof.lean` and
`Zjson/ParserProof/Compiled/Entries.lean`. They are stated once here over
the model's `Heap`, `PtrDesc` and `storeBytes`, at the element width the
pointer carries. The two client modules keep only their width-specific
wrappers and their target proofs.

`Ptr.storeBytes_frame` packages the byte and initialisation frames of one
element store. `Ptr.read?_storeBytes_disjoint` turns that frame plus
`ElemDisjoint` into a width-independent read-preservation fact over both the
live and absent allocation cases.
-/
import Zjson.Semantics.Model.Store

set_option autoImplicit false

namespace Zjson.Semantics.Model

open Zjson.Core


/-! ## Single-byte heap updates -/

namespace Heap

theorem setByte_lookup_self (h : Heap) (id : AllocId) (i : Nat) (v : UInt8) :
    (h.setByte id i v).lookup id = (h.lookup id).map (fun a => a.setByte i v) := by
  cases hlook : h.allocs id with
  | none => simp [Heap.setByte, Heap.lookup, hlook]
  | some a => simp [Heap.setByte, Heap.lookup, Heap.setAlloc, hlook]

theorem setByte_lookup_of_alloc_ne (h : Heap) {id id' : AllocId} (hne : id' ≠ id)
    (i : Nat) (v : UInt8) :
    (h.setByte id i v).lookup id' = h.lookup id' := by
  unfold Heap.setByte Heap.lookup Heap.setAlloc
  cases h.allocs id with
  | none => simp [Heap.lookup]
  | some a => simp [hne]

theorem setByte_byte?_self (h : Heap) (id : AllocId) (i : Nat) (v : UInt8) :
    (h.setByte id i v).byte? id i =
      (h.lookup id).bind (fun a => if a.inBounds i then some v else none) := by
  cases hlook : h.allocs id with
  | none => simp [Heap.byte?, Heap.setByte, Heap.lookup, hlook]
  | some a =>
      simp [Heap.byte?, Heap.setByte, Heap.lookup, Heap.setAlloc, hlook,
        Alloc.setByte, Alloc.inBounds]

theorem setByte_byte?_of_alloc_ne (h : Heap) {id id' : AllocId} (hne : id' ≠ id)
    (i j : Nat) (v : UInt8) :
    (h.setByte id i v).byte? id' j = h.byte? id' j := by
  unfold Heap.byte?
  rw [setByte_lookup_of_alloc_ne h hne i v]

theorem setByte_byte?_of_off_ne (h : Heap) (id : AllocId) (i j : Nat) (v : UInt8)
    (hne : j ≠ i) :
    (h.setByte id i v).byte? id j = h.byte? id j := by
  cases hlook : h.allocs id with
  | none => simp [Heap.byte?, Heap.setByte, Heap.lookup, hlook]
  | some a =>
      simp [Heap.byte?, Heap.setByte, Heap.lookup, Heap.setAlloc, hlook,
        Alloc.setByte, Alloc.inBounds, hne]

theorem setByte_initialized_self (h : Heap) (id : AllocId) (i : Nat) (v : UInt8)
    (a : Alloc) (hl : h.lookup id = some a) (hi : i < a.extent) :
    (h.setByte id i v).initialized id i = true := by
  unfold Heap.initialized Heap.setByte
  rw [hl]
  simp [Heap.lookup, Heap.setAlloc, Alloc.setByte, Alloc.readable, Alloc.inBounds, hi]

theorem setByte_initialized_of_alloc_ne (h : Heap) {id id' : AllocId} (hne : id' ≠ id)
    (i j : Nat) (v : UInt8) :
    (h.setByte id i v).initialized id' j = h.initialized id' j := by
  unfold Heap.initialized
  rw [setByte_lookup_of_alloc_ne h hne i v]

theorem setByte_initialized_of_off_ne (h : Heap) (id : AllocId) (i j : Nat)
    (v : UInt8) (hne : j ≠ i) :
    (h.setByte id i v).initialized id j = h.initialized id j := by
  cases hlook : h.allocs id with
  | none => simp [Heap.initialized, Heap.setByte, Heap.lookup, hlook]
  | some a =>
      simp [Heap.initialized, Heap.setByte, Heap.lookup, Heap.setAlloc, hlook,
        Alloc.setByte, Alloc.readable, Alloc.inBounds, hne]

theorem setByte_lookup_extent (h : Heap) (idStore id : AllocId) (i : Nat)
    (v : UInt8) (a' : Alloc) (hl : (h.setByte idStore i v).lookup id = some a') :
    ∃ a, h.lookup id = some a ∧ a'.extent = a.extent := by
  by_cases hid : id = idStore
  · subst idStore
    rw [setByte_lookup_self h id i v] at hl
    match hlook : h.lookup id with
    | none =>
        rw [hlook] at hl
        simp at hl
    | some a =>
        rw [hlook] at hl
        simp only [Option.map_some, Option.some.injEq] at hl
        refine ⟨a, ?_, ?_⟩
        · simp [hlook]
        · rw [← hl]
          rfl
  · rw [setByte_lookup_of_alloc_ne h hid i v] at hl
    exact ⟨a', hl, rfl⟩

theorem byte?_some (h : Heap) (id : AllocId) (off : Nat) (b : UInt8)
    (hb : h.byte? id off = some b) :
    ∃ a, h.lookup id = some a ∧ a.bytes off = b := by
  unfold Heap.byte? at hb
  cases hl : h.lookup id with
  | none => simp [hl] at hb
  | some a =>
      simp only [hl, Option.bind_some] at hb
      split at hb
      · simp only [Option.some.injEq] at hb
        exact ⟨a, rfl, hb⟩
      · simp at hb

theorem byte?_of_lookup (h : Heap) (id : AllocId) (a : Alloc)
    (ha : h.lookup id = some a) (off : Nat) (hb : off < a.extent) :
    h.byte? id off = some (a.bytes off) := by
  unfold Heap.byte?
  rw [ha]
  simp [Alloc.inBounds, hb]

theorem initialized_of_lookup (h : Heap) (id : AllocId) (a : Alloc)
    (ha : h.lookup id = some a) (off : Nat) :
    h.initialized id off = a.readable off := by
  unfold Heap.initialized
  rw [ha]

end Heap


/-! ## Store loops, element stores and pointer reads -/

namespace Ptr

theorem uninit?_eq_none_iff (a : Alloc) (base n : Nat) :
    Ptr.uninit? a base n = none ↔ ∀ j, j < n → a.readable (base + j) = true := by
  induction n with
  | zero => simp [Ptr.uninit?]
  | succ n ih =>
      simp only [Ptr.uninit?]
      by_cases h : a.readable (base + n) = true
      · rw [if_pos h, ih]
        constructor
        · intro hall j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hall j hj
          · exact h
        · intro hall j hj
          exact hall j (Nat.lt_succ_of_lt hj)
      · rw [if_neg h]
        constructor
        · intro hnone
          simp at hnone
        · intro hall
          exact absurd (hall n (Nat.lt_succ_self n)) h

theorem bytesNat_congr (a a' : Alloc) (base n : Nat)
    (h : ∀ j, j < n → a'.bytes (base + j) = a.bytes (base + j)) :
    Ptr.bytesNat a' base n = Ptr.bytesNat a base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Ptr.bytesNat, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        h n (Nat.lt_succ_self n)]

/-- `BytesNat` splits at an index: the first `m` bytes are the low part. -/
theorem bytesNat_add (a : Alloc) (base m n : Nat) :
    Ptr.bytesNat a base (m + n) =
      Ptr.bytesNat a base m + 2 ^ (8 * m) * Ptr.bytesNat a (base + m) n := by
  induction n with
  | zero =>
      show Ptr.bytesNat a base m = Ptr.bytesNat a base m + 2 ^ (8 * m) * 0
      simp
  | succ n ih =>
      simp only [Nat.add_succ, Ptr.bytesNat]
      simp only [show Ptr.bytesNat a base (Nat.add m n) =
          Ptr.bytesNat a base m + 2 ^ (8 * m) * Ptr.bytesNat a (base + m) n from ih]
      simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      have hb : a.bytes (base + Nat.add m n) = a.bytes (base + m + n) := by
        rw [Nat.add_assoc]
        rfl
      rw [hb]
      rw [Nat.mul_add]
      rw [show 2 ^ (8 * Nat.add m n) = 2 ^ (8 * m) * 2 ^ (8 * n) by
        simp [Nat.mul_add, Nat.pow_add]]
      ac_rfl

/-- The little-endian byte assembly of a word whose byte `j` is `wordByte v j`
is `v` modulo the assembled width. -/
theorem bytesNat_of_wordByte (a : Alloc) (base v n : Nat)
    (hb : ∀ j, j < n → a.bytes (base + j) = wordByte v j) :
    Ptr.bytesNat a base n = v % 2 ^ (8 * n) := by
  induction n with
  | zero =>
      simp only [Ptr.bytesNat]
      rw [Nat.mod_one]
  | succ n ih =>
      simp only [Ptr.bytesNat]
      rw [hb n (Nat.lt_succ_self n)]
      rw [ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))]
      simp only [wordByte, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      rw [Nat.pow_mul, Nat.pow_mul]
      have hstep := Nat.mod_pow_succ (x := v) (b := 2 ^ 8) (k := n)
      rw [hstep]
      ac_rfl

private theorem storeLoop_byte?_outside_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId) (off : Nat),
      n - k = m → ¬ (id = alloc ∧ base + k ≤ off ∧ off < base + n) →
      (Ptr.storeLoop h alloc base v n k).byte? id off = h.byte? id off
  | 0, h, alloc, base, v, n, k, id, off, hm, hnot => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)]
  | m + 1, h, alloc, base, v, n, k, id, off, hm, hnot => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      rw [storeLoop_byte?_outside_aux m
        (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))) alloc base v n (k + 1)
        id off (by omega) (by
          intro hw
          exact hnot ⟨hw.1, by omega, hw.2.2⟩)]
      by_cases hid : id = alloc
      · subst id
        have hoff : off ≠ base + k := by
          intro hoff
          exact hnot ⟨rfl, by omega, by omega⟩
        exact Heap.setByte_byte?_of_off_ne h alloc (base + k) off
          (UInt8.ofNat (Nat.shiftRight v (8 * k))) hoff
      · exact Heap.setByte_byte?_of_alloc_ne h hid (base + k) off
          (UInt8.ofNat (Nat.shiftRight v (8 * k)))

theorem storeLoop_byte?_outside (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (off : Nat)
    (hnot : ¬ (id = alloc ∧ base + k ≤ off ∧ off < base + n)) :
    (Ptr.storeLoop h alloc base v n k).byte? id off = h.byte? id off :=
  storeLoop_byte?_outside_aux (n - k) h alloc base v n k id off rfl hnot

private theorem storeLoop_initialized_outside_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId) (off : Nat),
      n - k = m → ¬ (id = alloc ∧ base + k ≤ off ∧ off < base + n) →
      (Ptr.storeLoop h alloc base v n k).initialized id off = h.initialized id off
  | 0, h, alloc, base, v, n, k, id, off, hm, hnot => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)]
  | m + 1, h, alloc, base, v, n, k, id, off, hm, hnot => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      rw [storeLoop_initialized_outside_aux m
        (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))) alloc base v n (k + 1)
        id off (by omega) (by
          intro hw
          exact hnot ⟨hw.1, by omega, hw.2.2⟩)]
      by_cases hid : id = alloc
      · subst id
        have hoff : off ≠ base + k := by
          intro hoff
          exact hnot ⟨rfl, by omega, by omega⟩
        exact Heap.setByte_initialized_of_off_ne h alloc (base + k) off
          (UInt8.ofNat (Nat.shiftRight v (8 * k))) hoff
      · exact Heap.setByte_initialized_of_alloc_ne h hid (base + k) off
          (UInt8.ofNat (Nat.shiftRight v (8 * k)))

theorem storeLoop_initialized_outside (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (off : Nat)
    (hnot : ¬ (id = alloc ∧ base + k ≤ off ∧ off < base + n)) :
    (Ptr.storeLoop h alloc base v n k).initialized id off = h.initialized id off :=
  storeLoop_initialized_outside_aux (n - k) h alloc base v n k id off rfl hnot

private theorem storeLoop_extent_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId) (a' : Alloc),
      n - k = m → (Ptr.storeLoop h alloc base v n k).lookup id = some a' →
      ∃ a, h.lookup id = some a ∧ a'.extent = a.extent
  | 0, h, alloc, base, v, n, k, id, a', hm, hl => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)] at hl
      exact ⟨a', hl, rfl⟩
  | m + 1, h, alloc, base, v, n, k, id, a', hm, hl => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt] at hl
      rcases storeLoop_extent_aux m
        (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))) alloc base v n (k + 1)
        id a' (by omega) hl with ⟨a'', hl'', hext⟩
      rcases Heap.setByte_lookup_extent h alloc id (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))) a'' hl''
        with ⟨a, hla, hext2⟩
      exact ⟨a, hla, hext.trans hext2⟩

theorem storeLoop_extent (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (a' : Alloc)
    (hl : (Ptr.storeLoop h alloc base v n k).lookup id = some a') :
    ∃ a, h.lookup id = some a ∧ a'.extent = a.extent :=
  storeLoop_extent_aux (n - k) h alloc base v n k id a' rfl hl

private theorem storeLoop_byte?_in_range_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (off : Nat),
      n - k = m → base + k ≤ off → off < base + n →
      (∃ a, h.lookup alloc = some a) →
      (∀ a, h.lookup alloc = some a → off < a.extent) →
      (Ptr.storeLoop h alloc base v n k).byte? alloc off = some (wordByte v (off - base))
  | 0, h, alloc, base, v, n, k, off, hm, hlo, hhi, hlive, hext => by
      have hle : n ≤ k := by omega
      omega
  | m + 1, h, alloc, base, v, n, k, off, hm, hlo, hhi, hlive, hext => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      by_cases hoff : off = base + k
      · subst hoff
        rw [storeLoop_byte?_outside (h := h.setByte alloc (base + k)
              (UInt8.ofNat (Nat.shiftRight v (8 * k)))) (alloc := alloc)
          (base := base) (v := v) (n := n) (k := k + 1) (id := alloc) (off := base + k)
          (by omega)]
        rw [Heap.setByte_byte?_self]
        rcases hlive with ⟨a, ha⟩
        have hin : a.inBounds (base + k) = true := by
          have hlt' := hext a ha
          simpa [Alloc.inBounds] using hlt'
        rw [ha]
        simp only [Option.bind_some]
        rw [if_pos hin]
        congr 1
        simp [wordByte, Nat.add_sub_cancel_left, Nat.shiftRight_eq']
      · have hoff' : base + (k + 1) ≤ off := by omega
        exact storeLoop_byte?_in_range_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) off (by omega) hoff' hhi
          (by
            rcases hlive with ⟨a, ha⟩
            exact ⟨a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))),
              by
                rw [Heap.setByte_lookup_self h alloc (base + k)
                  (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha]
                rfl⟩)
          (by
            intro a' ha'
            rcases hlive with ⟨a, ha⟩
            rw [Heap.setByte_lookup_self h alloc (base + k)
              (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha] at ha'
            simp only [Option.map_some, Option.some.injEq] at ha'
            rw [← ha']
            simpa [Alloc.setByte] using hext a ha)

theorem storeLoop_byte?_in_range (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (off : Nat) (hlo : base + k ≤ off) (hhi : off < base + n)
    (hlive : ∃ a, h.lookup alloc = some a)
    (hext : ∀ a, h.lookup alloc = some a → off < a.extent) :
    (Ptr.storeLoop h alloc base v n k).byte? alloc off = some (wordByte v (off - base)) :=
  storeLoop_byte?_in_range_aux (n - k) h alloc base v n k off rfl hlo hhi hlive hext

private theorem storeLoop_initialized_in_range_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (off : Nat),
      n - k = m → base + k ≤ off → off < base + n →
      (∃ a, h.lookup alloc = some a) →
      (∀ a, h.lookup alloc = some a → off < a.extent) →
      (Ptr.storeLoop h alloc base v n k).initialized alloc off = true
  | 0, h, alloc, base, v, n, k, off, hm, hlo, hhi, hlive, hext => by
      have hle : n ≤ k := by omega
      omega
  | m + 1, h, alloc, base, v, n, k, off, hm, hlo, hhi, hlive, hext => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      by_cases hoff : off = base + k
      · subst hoff
        rw [storeLoop_initialized_outside (h := h.setByte alloc (base + k)
              (UInt8.ofNat (Nat.shiftRight v (8 * k)))) (alloc := alloc)
          (base := base) (v := v) (n := n) (k := k + 1) (id := alloc) (off := base + k)
          (by omega)]
        rcases hlive with ⟨a, ha⟩
        exact Heap.setByte_initialized_self h alloc (base + k)
          (UInt8.ofNat (Nat.shiftRight v (8 * k))) a ha (hext a ha)
      · have hoff' : base + (k + 1) ≤ off := by omega
        exact storeLoop_initialized_in_range_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) off (by omega) hoff' hhi
          (by
            rcases hlive with ⟨a, ha⟩
            exact ⟨a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))),
              by
                rw [Heap.setByte_lookup_self h alloc (base + k)
                  (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha]
                rfl⟩)
          (by
            intro a' ha'
            rcases hlive with ⟨a, ha⟩
            rw [Heap.setByte_lookup_self h alloc (base + k)
              (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha] at ha'
            simp only [Option.map_some, Option.some.injEq] at ha'
            rw [← ha']
            simpa [Alloc.setByte] using hext a ha)

theorem storeLoop_initialized_in_range (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (off : Nat) (hlo : base + k ≤ off) (hhi : off < base + n)
    (hlive : ∃ a, h.lookup alloc = some a)
    (hext : ∀ a, h.lookup alloc = some a → off < a.extent) :
    (Ptr.storeLoop h alloc base v n k).initialized alloc off = true :=
  storeLoop_initialized_in_range_aux (n - k) h alloc base v n k off rfl hlo hhi hlive hext

theorem storeBytes_byte?_outside (h : Heap) (p : PtrDesc) (i : Nat) (v : Nat)
    {id : AllocId} {off : Nat} (hnot : ¬ InElem p i id off) :
    (storeBytes h p i v).byte? id off = h.byte? id off := by
  simpa [storeBytes] using
    storeLoop_byte?_outside h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0 id off hnot

theorem storeBytes_initialized_outside (h : Heap) (p : PtrDesc) (i : Nat) (v : Nat)
    {id : AllocId} {off : Nat} (hnot : ¬ InElem p i id off) :
    (storeBytes h p i v).initialized id off = h.initialized id off := by
  simpa [storeBytes] using
    storeLoop_initialized_outside h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0 id off hnot

theorem readFault?_eq_none_iff (p : PtrDesc) (h : Heap) (i : Nat) (a : Alloc)
    (hl : h.lookup p.alloc = some a) :
    (Ptr.readFault? p h i = none) ↔
      (p.offset + i * p.elem.bytes + p.elem.bytes ≤ a.extent ∧
       ∀ j, j < p.elem.bytes → a.readable (p.offset + i * p.elem.bytes + j) = true) := by
  unfold Ptr.readFault?
  rw [hl]
  by_cases hb : p.offset + i * p.elem.bytes + p.elem.bytes ≤ a.extent
  · simp only [decide_eq_true_eq, hb, ite_true]
    rw [uninit?_eq_none_iff]
    simp [hb]
  · simp [decide_eq_true_eq, hb]

theorem read?_fault_none (p : PtrDesc) (h : Heap) (i : Nat) {w : Nat}
    (hr : Ptr.read? p h i = .ok w) : Ptr.readFault? p h i = none := by
  unfold Ptr.read? at hr
  cases hf : Ptr.readFault? p h i with
  | none => rfl
  | some f => simp [hf] at hr

theorem read?_of_fault_none (p : PtrDesc) (h : Heap) (i : Nat) (a : Alloc)
    (ha : h.lookup p.alloc = some a) (hf : Ptr.readFault? p h i = none) :
    Ptr.read? p h i = .ok (Ptr.bytesNat a (p.offset + i * p.elem.bytes) p.elem.bytes) := by
  unfold Ptr.read?
  rw [hf]
  simp only [ha]

theorem read?_value (p : PtrDesc) (h : Heap) (i : Nat) {w : Nat}
    (hr : Ptr.read? p h i = .ok w) (a : Alloc) (ha : h.lookup p.alloc = some a) :
    w = Ptr.bytesNat a (p.offset + i * p.elem.bytes) p.elem.bytes := by
  have hf := read?_fault_none p h i hr
  have h := read?_of_fault_none p h i a ha hf
  rw [h] at hr
  injection hr with hw
  exact hw.symm

theorem writeFault?_none_extent (p : PtrDesc) (h : Heap) (i : Nat)
    (hwf : Ptr.writeFault? p h i = none) :
    ∃ a, h.lookup p.alloc = some a ∧
      p.offset + i * p.elem.bytes + p.elem.bytes ≤ a.extent := by
  unfold Ptr.writeFault? at hwf
  by_cases hc : p.isConst
  · rw [if_pos hc] at hwf
    simp at hwf
  · rw [if_neg hc] at hwf
    cases hl : h.lookup p.alloc with
    | none => simp [hl] at hwf
    | some a =>
        by_cases hb : p.offset + i * p.elem.bytes + p.elem.bytes ≤ a.extent
        · exact ⟨a, rfl, hb⟩
        · exfalso
          have hdec : decide (p.offset + i * p.elem.bytes + p.elem.bytes ≤ a.extent) = false := by
            rw [decide_eq_false_iff_not]
            exact hb
          simp [hl, hdec] at hwf

private theorem storeLoop_lookup_some_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId) (a : Alloc),
      n - k = m → h.lookup id = some a →
      ∃ a', (Ptr.storeLoop h alloc base v n k).lookup id = some a' ∧ a'.extent = a.extent
  | 0, h, alloc, base, v, n, k, id, a, hm, ha => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)]
      exact ⟨a, ha, rfl⟩
  | m + 1, h, alloc, base, v, n, k, id, a, hm, ha => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      by_cases hid : id = alloc
      · subst id
        have hstep : (h.setByte alloc (base + k)
            (UInt8.ofNat (Nat.shiftRight v (8 * k)))).lookup alloc =
            some (a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))) := by
          rw [Heap.setByte_lookup_self h alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha]
          rfl
        rcases storeLoop_lookup_some_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) alloc
          (a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))) (by omega) hstep
          with ⟨a', ha', hext⟩
        exact ⟨a', ha', by simpa [Alloc.setByte] using hext⟩
      · have hstep : (h.setByte alloc (base + k)
            (UInt8.ofNat (Nat.shiftRight v (8 * k)))).lookup id = some a := by
          rw [Heap.setByte_lookup_of_alloc_ne h hid (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))]
          exact ha
        exact storeLoop_lookup_some_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) id a (by omega) hstep

theorem storeLoop_lookup_some (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (a : Alloc) (ha : h.lookup id = some a) :
    ∃ a', (Ptr.storeLoop h alloc base v n k).lookup id = some a' ∧ a'.extent = a.extent :=
  storeLoop_lookup_some_aux (n - k) h alloc base v n k id a rfl ha

theorem storeBytes_lookup_some (h : Heap) (p : PtrDesc) (i v : Nat)
    (id : AllocId) (a : Alloc) (ha : h.lookup id = some a) :
    ∃ a', (storeBytes h p i v).lookup id = some a' ∧ a'.extent = a.extent := by
  simpa [storeBytes] using storeLoop_lookup_some h p.alloc (p.offset + i * p.elem.bytes)
    v p.elem.bytes 0 id a ha

private theorem storeLoop_lookup_none_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId),
      n - k = m → h.lookup id = none →
      (Ptr.storeLoop h alloc base v n k).lookup id = none
  | 0, h, alloc, base, v, n, k, id, hm, ha => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)]
      exact ha
  | m + 1, h, alloc, base, v, n, k, id, hm, ha => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      by_cases hid : id = alloc
      · subst id
        have hstep : (h.setByte alloc (base + k)
            (UInt8.ofNat (Nat.shiftRight v (8 * k)))).lookup alloc = none := by
          rw [Heap.setByte_lookup_self h alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha]
          rfl
        exact storeLoop_lookup_none_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) alloc (by omega) hstep
      · have hstep : (h.setByte alloc (base + k)
            (UInt8.ofNat (Nat.shiftRight v (8 * k)))).lookup id = none := by
          rw [Heap.setByte_lookup_of_alloc_ne h hid (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))]
          exact ha
        exact storeLoop_lookup_none_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) id (by omega) hstep

theorem storeLoop_lookup_none (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (ha : h.lookup id = none) :
    (Ptr.storeLoop h alloc base v n k).lookup id = none :=
  storeLoop_lookup_none_aux (n - k) h alloc base v n k id rfl ha

theorem storeBytes_lookup_none (h : Heap) (p : PtrDesc) (i v : Nat)
    (id : AllocId) (ha : h.lookup id = none) :
    (storeBytes h p i v).lookup id = none := by
  simpa [storeBytes] using storeLoop_lookup_none h p.alloc (p.offset + i * p.elem.bytes)
    v p.elem.bytes 0 id ha

theorem uninit?_congr (a a' : Alloc) (base n : Nat)
    (h : ∀ t, t < n → a'.readable (base + t) = a.readable (base + t)) :
    Ptr.uninit? a' base n = Ptr.uninit? a base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Ptr.uninit?]
      rw [h n (Nat.lt_succ_self n), ih (fun t ht => h t (Nat.lt_succ_of_lt ht))]

private theorem storeLoop_lookup_frame_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId),
      n - k = m → id ≠ alloc →
      (Ptr.storeLoop h alloc base v n k).lookup id = h.lookup id
  | 0, h, alloc, base, v, n, k, id, hm, hne => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)]
  | m + 1, h, alloc, base, v, n, k, id, hm, hne => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      rw [storeLoop_lookup_frame_aux m
        (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
        alloc base v n (k + 1) id (by omega) hne]
      exact Heap.setByte_lookup_of_alloc_ne h hne (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))

theorem storeLoop_lookup_other_alloc (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (hne : id ≠ alloc) :
    (Ptr.storeLoop h alloc base v n k).lookup id = h.lookup id :=
  storeLoop_lookup_frame_aux (n - k) h alloc base v n k id rfl hne

theorem storeBytes_lookup_other_alloc (h : Heap) (p q : PtrDesc) (i v : Nat)
    (hne : p.alloc ≠ q.alloc) :
    (storeBytes h q i v).lookup p.alloc = h.lookup p.alloc := by
  simpa [storeBytes] using
    storeLoop_lookup_other_alloc h q.alloc (q.offset + i * q.elem.bytes) v q.elem.bytes 0
      p.alloc hne

theorem writeFault?_storeBytes (h : Heap) (p q : PtrDesc) (i j v : Nat) :
    Ptr.writeFault? p (storeBytes h q i v) j = Ptr.writeFault? p h j := by
  by_cases hc : p.isConst = false
  · cases hl : h.lookup p.alloc with
    | none =>
        have hH : (storeBytes h q i v).lookup p.alloc = none :=
          storeBytes_lookup_none h q i v p.alloc hl
        simp [Ptr.writeFault?, hc, hl, hH]
    | some a =>
        rcases storeBytes_lookup_some h q i v p.alloc a hl with ⟨a', ha', hext⟩
        simp [Ptr.writeFault?, hc, hl, ha', hext]
  · have hct : p.isConst = true := by simpa using hc
    simp [Ptr.writeFault?, hct]

theorem read?_eq_of_heapFrame {h h' : Heap} {p : PtrDesc} {a a' : Alloc}
    {ex : AllocId → Nat → Prop} (hfr : HeapFrame h h' ex)
    (ha : h.lookup p.alloc = some a) (ha' : h'.lookup p.alloc = some a')
    (hext : a'.extent = a.extent) {j : Nat}
    (hdisj : ∀ t, t < p.elem.bytes → ¬ ex p.alloc (p.offset + j * p.elem.bytes + t)) :
    Ptr.read? p h' j = Ptr.read? p h j := by
  have hfault : Ptr.readFault? p h' j = Ptr.readFault? p h j := by
    unfold Ptr.readFault?
    rw [ha', ha]
    by_cases hb : p.offset + j * p.elem.bytes + p.elem.bytes ≤ a.extent
    · have hb' : p.offset + j * p.elem.bytes + p.elem.bytes ≤ a'.extent := by
        rw [hext]; exact hb
      simp only [decide_eq_true_eq, hb, hb', ite_true]
      apply uninit?_congr
      intro t ht
      have hinit := hfr.2 p.alloc (p.offset + j * p.elem.bytes + t) (hdisj t ht)
      rw [Heap.initialized_of_lookup h' p.alloc a' ha',
          Heap.initialized_of_lookup h p.alloc a ha] at hinit
      exact hinit
    · have hb' : ¬ (p.offset + j * p.elem.bytes + p.elem.bytes ≤ a'.extent) := by
        rw [hext]; exact hb
      simp only [decide_eq_true_eq, hb, hb', ite_false]
  cases hf : Ptr.readFault? p h j with
  | some f => simp [Ptr.read?, hfault, hf]
  | none =>
      rw [read?_of_fault_none p h' j a' ha' (by rw [hfault]; exact hf),
          read?_of_fault_none p h j a ha hf]
      have hbytes : Ptr.bytesNat a' (p.offset + j * p.elem.bytes) p.elem.bytes =
          Ptr.bytesNat a (p.offset + j * p.elem.bytes) p.elem.bytes := by
        apply bytesNat_congr
        intro t ht
        rcases (readFault?_eq_none_iff p h j a ha).mp hf with ⟨hb, _⟩
        have hlt : p.offset + j * p.elem.bytes + t < a.extent := by omega
        have hlt' : p.offset + j * p.elem.bytes + t < a'.extent := by rw [hext]; exact hlt
        have hb1 : h.byte? p.alloc (p.offset + j * p.elem.bytes + t) =
            some (a.bytes (p.offset + j * p.elem.bytes + t)) :=
          Heap.byte?_of_lookup h p.alloc a ha _ hlt
        have hb2 : h'.byte? p.alloc (p.offset + j * p.elem.bytes + t) =
            some (a'.bytes (p.offset + j * p.elem.bytes + t)) :=
          Heap.byte?_of_lookup h' p.alloc a' ha' _ hlt'
        have hs : some (a'.bytes (p.offset + j * p.elem.bytes + t)) =
            some (a.bytes (p.offset + j * p.elem.bytes + t)) := by
          rw [← hb2, hfr.1 p.alloc (p.offset + j * p.elem.bytes + t) (hdisj t ht), hb1]
        exact Option.some.inj hs
      rw [hbytes]

/-- One element store preserves every byte and initialisation bit outside
that element's byte range. -/
theorem storeBytes_frame (h : Heap) (p : PtrDesc) (i v : Nat) :
    HeapFrame h (storeBytes h p i v) (InElem p i) :=
  ⟨fun _ _ hnot => storeBytes_byte?_outside h p i v hnot,
   fun _ _ hnot => storeBytes_initialized_outside h p i v hnot⟩

/-- A read of one pointer element is unchanged by a store to a disjoint element,
whatever the element widths are. A dead source allocation stays dead, and a
live one keeps its extent and every byte the read observes. -/
theorem read?_storeBytes_disjoint
    (h : Heap) (dst src : PtrDesc) (i j v : Nat)
    (apart : ElemDisjoint dst i src j) :
    Ptr.read? src (storeBytes h dst i v) j = Ptr.read? src h j := by
  cases hl : h.lookup src.alloc with
  | none =>
      have hnone : (storeBytes h dst i v).lookup src.alloc = none := by
        by_cases halloc : src.alloc = dst.alloc
        · rw [halloc] at hl ⊢
          exact storeBytes_lookup_none h dst i v dst.alloc hl
        · exact (storeBytes_lookup_other_alloc h src dst i v halloc).trans hl
      simp only [Ptr.read?, Ptr.readFault?, hl, hnone]
  | some a =>
      rcases storeBytes_lookup_some h dst i v src.alloc a hl with ⟨a', ha', hext⟩
      apply read?_eq_of_heapFrame (hfr := storeBytes_frame h dst i v)
        (ha := hl) (ha' := ha') (hext := hext)
      intro t ht hmem
      rcases apart with hne | hlo | hhi
      · exact hne hmem.1.symm
      · simp only [InElem] at hmem
        omega
      · simp only [InElem] at hmem
        omega

/-- A checked store followed by a read at the same element observes the stored
value, at the element width the pointer carries. -/
theorem read?_storeBytes_self (h : Heap) (p : PtrDesc) (i v : Nat)
    (writable : Ptr.writeFault? p h i = none)
    (fits : v < 2 ^ (8 * p.elem.bytes)) :
    Ptr.read? p (storeBytes h p i v) i = .ok v := by
  rcases Ptr.writeFault?_none_extent p h i writable with ⟨a, ha, hbound⟩
  rcases Ptr.storeBytes_lookup_some h p i v p.alloc a ha with ⟨a', ha', hext⟩
  have hbound' : p.offset + i * p.elem.bytes + p.elem.bytes ≤ a'.extent := by
    rw [hext]
    exact hbound
  have hext0 : ∀ t, t < p.elem.bytes → ∀ a0, h.lookup p.alloc = some a0 →
      p.offset + i * p.elem.bytes + t < a0.extent := by
    intro t ht a0 ha0
    rw [ha] at ha0
    have heq : a0 = a := by simpa using ha0.symm
    rw [heq]
    omega
  have hbyte : ∀ t, t < p.elem.bytes →
      a'.bytes (p.offset + i * p.elem.bytes + t) = wordByte v t := by
    intro t ht
    have hbit : (storeBytes h p i v).byte? p.alloc
        (p.offset + i * p.elem.bytes + t) = some (wordByte v t) := by
      have hs := Ptr.storeLoop_byte?_in_range h p.alloc
        (p.offset + i * p.elem.bytes) v p.elem.bytes 0
        (p.offset + i * p.elem.bytes + t) (by omega) (by omega)
        ⟨a, ha⟩ (hext0 t ht)
      simpa [storeBytes, Nat.add_sub_cancel_left] using hs
    rcases Heap.byte?_some (storeBytes h p i v) p.alloc
      (p.offset + i * p.elem.bytes + t) (wordByte v t) hbit with ⟨a3, ha3, hb3⟩
    rw [ha'] at ha3
    have heq : a3 = a' := by simpa using ha3.symm
    rw [heq] at hb3
    exact hb3
  have hinit : ∀ t, t < p.elem.bytes →
      a'.readable (p.offset + i * p.elem.bytes + t) = true := by
    intro t ht
    have hbit : (storeBytes h p i v).initialized p.alloc
        (p.offset + i * p.elem.bytes + t) = true := by
      have hs := Ptr.storeLoop_initialized_in_range h p.alloc
        (p.offset + i * p.elem.bytes) v p.elem.bytes 0
        (p.offset + i * p.elem.bytes + t) (by omega) (by omega)
        ⟨a, ha⟩ (hext0 t ht)
      simpa [storeBytes] using hs
    rw [Heap.initialized_of_lookup (storeBytes h p i v) p.alloc a' ha'
      (p.offset + i * p.elem.bytes + t)] at hbit
    exact hbit
  have hf : Ptr.readFault? p (storeBytes h p i v) i = none := by
    rw [Ptr.readFault?_eq_none_iff p (storeBytes h p i v) i a' ha']
    exact ⟨hbound', hinit⟩
  rw [Ptr.read?_of_fault_none p (storeBytes h p i v) i a' ha' hf]
  have hval : Ptr.bytesNat a' (p.offset + i * p.elem.bytes) p.elem.bytes = v := by
    rw [Ptr.bytesNat_of_wordByte a' (p.offset + i * p.elem.bytes) v p.elem.bytes hbyte,
      Nat.mod_eq_of_lt fits]
  rw [hval]

end Ptr


/-! ## Heap frames -/

namespace HeapFrame

theorem trans {h₁ h₂ h₃ : Heap} {ex₁ ex₂ : AllocId → Nat → Prop}
    (h₁₂ : HeapFrame h₁ h₂ ex₁) (h₂₃ : HeapFrame h₂ h₃ ex₂) :
    HeapFrame h₁ h₃ (fun id off => ex₁ id off ∨ ex₂ id off) := by
  refine ⟨?_, ?_⟩
  · intro id off hnot
    exact (h₂₃.1 id off (fun hx => hnot (Or.inr hx))).trans
      (h₁₂.1 id off (fun hx => hnot (Or.inl hx)))
  · intro id off hnot
    exact (h₂₃.2 id off (fun hx => hnot (Or.inr hx))).trans
      (h₁₂.2 id off (fun hx => hnot (Or.inl hx)))

end HeapFrame

end Zjson.Semantics.Model

#print axioms Zjson.Semantics.Model.Heap.setByte_lookup_self
#print axioms Zjson.Semantics.Model.Heap.setByte_lookup_of_alloc_ne
#print axioms Zjson.Semantics.Model.Heap.setByte_byte?_self
#print axioms Zjson.Semantics.Model.Heap.setByte_byte?_of_alloc_ne
#print axioms Zjson.Semantics.Model.Heap.setByte_byte?_of_off_ne
#print axioms Zjson.Semantics.Model.Heap.setByte_initialized_self
#print axioms Zjson.Semantics.Model.Heap.setByte_initialized_of_alloc_ne
#print axioms Zjson.Semantics.Model.Heap.setByte_initialized_of_off_ne
#print axioms Zjson.Semantics.Model.Heap.setByte_lookup_extent
#print axioms Zjson.Semantics.Model.Heap.byte?_some
#print axioms Zjson.Semantics.Model.Heap.byte?_of_lookup
#print axioms Zjson.Semantics.Model.Heap.initialized_of_lookup
#print axioms Zjson.Semantics.Model.Ptr.uninit?_eq_none_iff
#print axioms Zjson.Semantics.Model.Ptr.bytesNat_congr
#print axioms Zjson.Semantics.Model.Ptr.bytesNat_add
#print axioms Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
#print axioms Zjson.Semantics.Model.Ptr.storeLoop_byte?_outside
#print axioms Zjson.Semantics.Model.Ptr.storeLoop_initialized_outside
#print axioms Zjson.Semantics.Model.Ptr.storeLoop_extent
#print axioms Zjson.Semantics.Model.Ptr.storeLoop_byte?_in_range
#print axioms Zjson.Semantics.Model.Ptr.storeLoop_initialized_in_range
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_byte?_outside
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_initialized_outside
#print axioms Zjson.Semantics.Model.Ptr.readFault?_eq_none_iff
#print axioms Zjson.Semantics.Model.Ptr.read?_fault_none
#print axioms Zjson.Semantics.Model.Ptr.read?_of_fault_none
#print axioms Zjson.Semantics.Model.Ptr.read?_value
#print axioms Zjson.Semantics.Model.Ptr.writeFault?_none_extent
#print axioms Zjson.Semantics.Model.Ptr.storeLoop_lookup_some
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_lookup_some
#print axioms Zjson.Semantics.Model.Ptr.storeLoop_lookup_none
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_lookup_none
#print axioms Zjson.Semantics.Model.Ptr.uninit?_congr
#print axioms Zjson.Semantics.Model.Ptr.storeLoop_lookup_other_alloc
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_lookup_other_alloc
#print axioms Zjson.Semantics.Model.Ptr.writeFault?_storeBytes
#print axioms Zjson.Semantics.Model.Ptr.read?_eq_of_heapFrame
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_frame
#print axioms Zjson.Semantics.Model.Ptr.read?_storeBytes_disjoint
#print axioms Zjson.Semantics.Model.Ptr.read?_storeBytes_self
#print axioms Zjson.Semantics.Model.HeapFrame.trans
