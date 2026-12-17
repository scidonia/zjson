/-
The `Buffer` growth, append, and lifetime paths of the shipped encoder
(`python/src/zigolean_dumps.zig:82-213`): the capacity loop, the two growth
routes transcribed from `ensure`, the byte/slice/integer appenders, and
`reset`/`deinit`.

Source slices pinned by this module (whole file `python/src/zigolean_dumps.zig`,
sha256 `10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c`):
`ensure` `:134-159` (sha256 `3949077fbd40c493d9f35b28ae6f48734e6df4c5cb4c3909c798f9dfb110d814`),
`appendByte` `:161-165` (sha256 `c1f644af3d796213f43bd620ac9c3c3e6d76cacc6ede7e8733f62b579b68bd89`),
`appendSlice` `:167-172` (sha256 `8a910203eb231a196853d5563b48d85ab5567cf1a79f272db34c4fcad818d4df`),
`deinit` `:202-212` (sha256 `21c9af431793de90792f1abd91fc858a62efa49dc1c0e35751a8466fbedf50a9`).

`growCapAux` carries a `c = 0` base case that the source cannot reach: the
source starts the loop at `@max(cap, 8192)`, so its capacity is positive, and
the guard exists only because a zero capacity would make `c * 4` a fixed point
and the loop non-terminating.  `growCap` is the source's entry point.
-/
import Zjson.Theory.ZigSubset.Encoder.Externs

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Core (AllocId)
open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Source pins -/

def ensureSourceText : String :=
  "    inline fn ensure(self: *Buffer, extra: usize) EncodeError!void {
        const need = std.math.add(usize, self.len, extra) catch return error.NoMemory;
        if (need <= self.cap) return;
        if (self.owner) |owner| {
            var new_cap: usize = @max(self.cap, 8192);
            while (new_cap < need) new_cap = std.math.mul(usize, new_cap, 4) catch return error.NoMemory;
            const raw = owner.grow(owner.ctx, self.heap, self.len, new_cap) orelse
                return error.NoMemory;
            const new: [*]u8 = @ptrCast(raw);
            if (self.heap == null) copyBytes(new, self.baseConst()[0..self.len]);
            self.heap = new;
            self.cap = new_cap;
            return;
        }
        // A document that outgrows the inline span starts at a page and then
        // quadruples: the copies before the final span are a fraction of the
        // text, where doubling would copy it twice over.
        var new_cap: usize = @max(self.cap, 8192);
        while (new_cap < need) new_cap = std.math.mul(usize, new_cap, 4) catch return error.NoMemory;
        const raw = malloc(new_cap) orelse return error.NoMemory;
        const new: [*]u8 = @ptrCast(raw);
        copyBytes(new, self.baseConst()[0..self.len]);
        if (self.heap) |old| free(old);
        self.heap = new;
        self.cap = new_cap;
    }
"

def ensureSha256 : String := "3949077fbd40c493d9f35b28ae6f48734e6df4c5cb4c3909c798f9dfb110d814"

def appendByteSourceText : String :=
  "    pub inline fn appendByte(self: *Buffer, b: u8) EncodeError!void {
        if (self.len >= self.cap) try self.ensure(1);
        self.base()[self.len] = b;
        self.len += 1;
    }
"

def appendByteSha256 : String := "c1f644af3d796213f43bd620ac9c3c3e6d76cacc6ede7e8733f62b579b68bd89"

def appendSliceSourceText : String :=
  "    pub inline fn appendSlice(self: *Buffer, s: []const u8) EncodeError!void {
        if (s.len == 0) return;
        if (s.len > self.cap - self.len) try self.ensure(s.len);
        copyBytes(self.base() + self.len, s);
        self.len += s.len;
    }
"

def appendSliceSha256 : String := "8a910203eb231a196853d5563b48d85ab5567cf1a79f272db34c4fcad818d4df"

def deinitSourceText : String :=
  "    pub fn deinit(self: *Buffer) void {
        if (self.owner) |owner| {
            owner.release(owner.ctx);
        } else if (self.heap) |p| {
            free(p);
        }
        self.heap = null;
        self.owner = null;
        self.len = 0;
        self.cap = inline_cap;
    }
"

def deinitSha256 : String := "21c9af431793de90792f1abd91fc858a62efa49dc1c0e35751a8466fbedf50a9"

-- `BufferHeapWritable` (defined once in `Encoder.Externs`) is the shared
-- writable-byte-view fact supplied by the growth walls.

/-! ## Capacity growth -/

def growCapAux (need c : Nat) : Option Nat :=
  if c < need then
    if c = 0 then none
    else if c * 4 < 2 ^ 64 then growCapAux need (c * 4) else none
  else some c
termination_by 2 ^ 64 - c

def growCap (cap need : Nat) : Option Nat := growCapAux need (Nat.max cap 8192)

theorem growCapAux_spec {need c c' : Nat} (hc0 : 0 < c) (hc : c < 2 ^ 64)
    (h : growCapAux need c = some c') : need ≤ c' ∧ c ≤ c' ∧ c' < 2 ^ 64 := by
  have key : ∀ d, ∀ c, 2 ^ 64 - c = d → 0 < c → c < 2 ^ 64 →
      growCapAux need c = some c' → need ≤ c' ∧ c ≤ c' ∧ c' < 2 ^ 64 :=
    fun d => Nat.strongRecOn d (fun d ih c hd hc0 hc h => by
      unfold growCapAux at h
      by_cases hlt : c < need
      · rw [if_pos hlt] at h
        by_cases hz : c = 0
        · rw [if_pos hz] at h
          cases h
        · rw [if_neg hz] at h
          by_cases hm : c * 4 < 2 ^ 64
          · rw [if_pos hm] at h
            obtain ⟨h1, h2, h3⟩ :=
              ih (2 ^ 64 - c * 4) (by omega) (c * 4) rfl (by omega) (by omega) h
            exact ⟨h1, by omega, h3⟩
          · rw [if_neg hm] at h
            cases h
      · rw [if_neg hlt] at h
        have hcc : c = c' := Option.some.inj h
        subst hcc
        exact ⟨by omega, Nat.le_refl c, hc⟩)
  exact key (2 ^ 64 - c) c rfl hc0 hc h

theorem growCap_some {cap need c : Nat} (hcap : cap < 2 ^ 64)
    (h : growCap cap need = some c) :
    need ≤ c ∧ Nat.max cap 8192 ≤ c ∧ c < 2 ^ 64 := by
  have h0 : 0 < Nat.max cap 8192 := by
    have h8 : 0 < 8192 := by decide
    exact Nat.lt_of_lt_of_le h8 (Nat.le_max_right cap 8192)
  have h2 : 8192 < 2 ^ 64 := by decide
  have hlt : Nat.max cap 8192 < 2 ^ 64 := by
    cases Nat.lt_or_ge cap 8192 with
    | inl h =>
        have hm : Nat.max cap 8192 = 8192 := Nat.max_eq_right (Nat.le_of_lt h)
        rw [hm]
        exact h2
    | inr h =>
        have hm : Nat.max cap 8192 = cap := Nat.max_eq_left h
        rw [hm]
        exact hcap
  exact growCapAux_spec h0 hlt h

/-! ## The growth transcription -/

def ensureWith
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (freeOp : Mem → Ptr → Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    (m : Mem) (b : BufferState) (extra : Nat) : Option (Mem × BufferState) :=
  if b.len + extra < 2 ^ 64 then
    if b.len + extra ≤ b.cap then some (m, b)
    else
      match growCap b.cap (b.len + extra) with
      | none => none
      | some newCap =>
        match b.owner with
        | some _ =>
          match grow m b.heap b.len newCap with
          | none => none
          | some (p, m1) =>
            if b.heap = none then
              match copyOp m1 b.storage b.len p with
              | none => none
              | some m2 => some (m2, { b with heap := some p, cap := newCap })
            else some (m1, { b with heap := some p, cap := newCap })
        | none =>
          match mallocOp m newCap with
          | none => none
          | some (p, m1) =>
            match copyOp m1 (BufferByte m b) b.len p with
            | none => none
            | some m2 =>
              let m3 := match b.heap with
                | none => m2
                | some old => freeOp m2 old
              some (m3, { b with heap := some p, cap := newCap })
  else none

def freeOrKeep (m : Mem) (p : Ptr) : Mem :=
  match m.free? p with
  | .ok m' => m'
  | .error _ => m

theorem freeOrKeep_spec {m : Mem} {p : Ptr} (hwf : m.WF) :
    (freeOrKeep m p).WF ∧
      (∀ j, j ≠ p.prov.id → (freeOrKeep m p).cells j = m.cells j) ∧
      (∀ j, j ≠ p.prov.id → (freeOrKeep m p).gens j = m.gens j) := by
  cases hf : m.free? p with
  | ok m' =>
      have hred : freeOrKeep m p = m' := by simp [freeOrKeep, hf]
      rw [hred]
      exact ⟨Mem.free_wf hwf hf, (fun j hj => Mem.free_other hf hj),
        (fun j _ => by rw [Mem.free_keeps_gens hf])⟩
  | error e =>
      have hred : freeOrKeep m p = m := by simp [freeOrKeep, hf]
      rw [hred]
      exact ⟨hwf, (fun j _ => rfl), (fun j _ => rfl)⟩

theorem ensure_noop {m : Mem} {b : BufferState} {extra : Nat}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWidth b)
    (hneed : b.len + extra < 2 ^ 64) (hfit : b.len + extra ≤ b.cap) :
    BufferEnsurePostFull m b extra m b := by
  refine ⟨?_, ?_, ?_, ?_, hbw, hwf⟩
  · intro _ _ _
    refine ⟨hfit, rfl, Nat.le_refl b.cap, hb, (fun k _ => rfl), ?_⟩
    cases b.heap with
    | none => trivial
    | some q => exact Or.inl rfl
  · intro k _
    rfl
  · exact bufferInit_of_wellFormed hb
  · intro id c c' hc hc'
    have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
    subst hcc
    exact ⟨rfl, rfl, rfl⟩

/-! ## The appenders -/

def appendByteM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (b : BufferState) (x : UInt8) : Option (Mem × BufferState) :=
  match if b.len >= b.cap then ensure m b 1 else some (m, b) with
  | none => none
  | some (m1, b1) =>
      if b1.len < b1.cap then
        (setByte m1 b1 b1.len x).map (fun r => (r.1, { r.2 with len := b1.len + 1 }))
      else none

/-! ### Byte-list plumbing and append helpers -/

private theorem getD_append_left {a b : List UInt8} {k : Nat} (hk : k < a.length) :
    (a ++ b).getD k 0 = a.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append,
    ite_eq_left hk]

private theorem getD_append_right (a b : List UInt8) (k : Nat) :
    (a ++ b).getD (a.length + k) 0 = b.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append,
    ite_eq_right (by omega : ¬ (a.length + k < a.length))]
  have hidx : a.length + k - a.length = k := by omega
  rw [hidx]

private theorem bufferBytes_setByte_append
    {m₀ m₁ m₂ m' : Mem} {b₀ b₁ b₂ b' : BufferState} {x : UInt8} {bs : List UInt8}
    (hbytes : BufferBytes m₀ b₀ bs)
    (hprefixB : ∀ k, k < b₀.len → BufferByte m₁ b₁ k = BufferByte m₀ b₀ k)
    (hprefixI : ∀ k, k < b₀.len → BufferInit m₁ b₁ k)
    (hwf₁ : m₁.WF) (hwell₁ : BufferWellFormed m₁ b₁)
    (hbw₁ : BufferHeapWidth b₁)
    (hlen₁ : b₁.len = b₀.len)
    (hcap₁ : b₁.len < b₁.cap)
    (hs : setByte m₁ b₁ b₁.len x = some (m₂, b₂))
    (hm' : m' = m₂)
    (hb' : b' = { b₂ with len := b₁.len + 1 }) :
    m'.WF ∧ BufferWellFormed m' b' ∧ BufferHeapWidth b' ∧
      BufferBytes m' b' (bs ++ [x]) ∧ b'.len = b₀.len + 1 ∧ b'.cap = b₁.cap := by
  rw [hm', hb']
  have hspec := setByte_spec hwf₁ hwell₁ hbw₁ hcap₁ hs
  obtain ⟨hm₂wf, hb₂len, hb₂cap, hb₂heap, hb₂own, hb₂stor, hb₂well, hbyte,
    hinit, hframeB, hframeI, hnone⟩ := hspec
  have hwell' : BufferWellFormed m₂ { b₂ with len := b₁.len + 1 } := by
    refine ⟨?_, hb₂well.inlineCap, hb₂well.heapLive, hb₂well.heapOffset,
      hb₂well.heapExtent, ?_⟩
    · show b₁.len + 1 ≤ b₂.cap
      rw [hb₂cap]
      omega
    · intro p c hp hc hgen k hk
      change k < b₁.len + 1 at hk
      have hp2 : b₂.heap = some p := hp
      by_cases hkl : k < b₁.len
      · exact hb₂well.heapPrefixInitialized p c hp2 hc hgen k (by rw [hb₂len]; exact hkl)
      · have hkeq : k = b₁.len := by omega
        subst hkeq
        have hbi : BufferInit m₂ b₂ b₁.len := hinit
        simp only [BufferInit, hp2] at hbi
        obtain ⟨c', hc', hgen', hinit'⟩ := hbi
        have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
        rw [hcc] at hinit'
        exact hinit'
  have hbw' : BufferHeapWidth { b₂ with len := b₁.len + 1 } := by
    intro p hp
    have hp2 : b₂.heap = some p := hp
    exact hbw₁ p (by rw [← hb₂heap]; exact hp2)
  have hbytes' : BufferBytes m₂ { b₂ with len := b₁.len + 1 } (bs ++ [x]) := by
    refine ⟨?_, ?_⟩
    · show b₁.len + 1 = (bs ++ [x]).length
      rw [hlen₁, hbytes.1, List.length_append]
      simp
    · intro k hk
      change k < b₁.len + 1 at hk
      by_cases hkl : k < b₁.len
      · have hk0 : k < b₀.len := by rw [← hlen₁]; exact hkl
        have hkcap : k < b₁.cap := Nat.lt_of_lt_of_le hkl (Nat.le_of_lt hcap₁)
        have hne : k ≠ b₁.len := by omega
        have hB := hframeB k hkcap hne
        have hI := (hframeI k hkcap hne).mpr (hprefixI k hk0)
        refine ⟨?_, ?_⟩
        · show BufferByte m₂ b₂ k = (bs ++ [x]).getD k 0
          rw [hB, hprefixB k hk0, (hbytes.2 k hk0).1]
          have hkbs : k < bs.length := by rw [← hbytes.1]; exact hk0
          exact (getD_append_left (b := [x]) hkbs).symm
        · show BufferInit m₂ b₂ k
          exact hI
      · have hkeq : k = b₁.len := by omega
        subst hkeq
        refine ⟨?_, ?_⟩
        · show BufferByte m₂ b₂ b₁.len = (bs ++ [x]).getD b₁.len 0
          rw [hbyte]
          rw [hlen₁, hbytes.1]
          have hr := getD_append_right bs [x] 0
          simpa using hr.symm
        · show BufferInit m₂ b₂ b₁.len
          exact hinit
  refine ⟨hm₂wf, hwell', hbw', hbytes', ?_, ?_⟩
  · show b₁.len + 1 = b₀.len + 1
    rw [hlen₁]
  · exact hb₂cap

private theorem bufferBytes_append_after_setBytes
    {m₀ m₁ m₂ m' : Mem} {b₀ b₁ b₂ b' : BufferState} {s bs : List UInt8}
    (hbytes : BufferBytes m₀ b₀ bs)
    (hprefixB : ∀ k, k < b₀.len → BufferByte m₁ b₁ k = BufferByte m₀ b₀ k)
    (hprefixI : ∀ k, k < b₀.len → BufferInit m₁ b₁ k)
    (hwf₁ : m₁.WF) (hwell₁ : BufferWellFormed m₁ b₁)
    (hbw₁ : BufferHeapWidth b₁)
    (hlen₁ : b₁.len = b₀.len)
    (hcap : b₀.len + s.length ≤ b₁.cap)
    (hs : setBytes m₁ b₁ b₁.len s = some (m₂, b₂))
    (hm' : m' = m₂)
    (hb' : b' = { b₂ with len := b₁.len + s.length }) :
    BufferBytes m' b' (bs ++ s) ∧ b'.len = b₀.len + s.length := by
  rw [hm', hb']
  have hk : ∀ i, i < s.length → b₁.len + i < b₁.cap := by
    intro i hi
    have h1 : b₁.len + i < b₁.len + s.length := by omega
    have h2 : b₁.len + s.length ≤ b₁.cap := by rw [hlen₁]; exact hcap
    omega
  have hspec := setBytes_spec hwf₁ hwell₁ hbw₁ hk hs
  obtain ⟨hm₂wf, hb₂len, hb₂cap, hb₂heap, hb₂well, hbytes₂,
    hframeB, hframeI, hnone⟩ := hspec
  have hlen' : ({ b₂ with len := b₁.len + s.length } : BufferState).len =
      (bs ++ s).length := by
    show b₁.len + s.length = (bs ++ s).length
    rw [hlen₁, hbytes.1, List.length_append]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact hlen'
    · intro k hklt
      change k < b₁.len + s.length at hklt
      by_cases hk0 : k < b₀.len
      · have hkcap : k < b₁.cap := by omega
        have hne : ∀ i, i < s.length → k ≠ b₁.len + i := by
          intro i hi hEq
          have : b₀.len ≤ k := by rw [hlen₁] at hEq; omega
          omega
        have hB := hframeB k hkcap hne
        have hI := (hframeI k hkcap hne).mpr (hprefixI k hk0)
        refine ⟨?_, ?_⟩
        · show BufferByte m₂ b₂ k = (bs ++ s).getD k 0
          rw [hB, hprefixB k hk0]
          have hkbs : k < bs.length := by rw [← hbytes.1]; exact hk0
          rw [(hbytes.2 k hk0).1, getD_append_left (b := s) hkbs]
        · show BufferInit m₂ b₂ k
          exact hI
      · have hge : b₀.len ≤ k := Nat.le_of_not_lt hk0
        obtain ⟨i, hi⟩ : ∃ i, k = b₀.len + i := ⟨k - b₀.len, by omega⟩
        have hi' : i < s.length := by omega
        have hmem := hbytes₂ i hi'
        have hidx : b₁.len + i = k := by rw [hlen₁]; exact hi.symm
        refine ⟨?_, ?_⟩
        · show BufferByte m₂ b₂ k = (bs ++ s).getD k 0
          rw [← hidx]
          rw [hmem.1]
          rw [hlen₁, hbytes.1]
          exact (getD_append_right bs s i).symm
        · show BufferInit m₂ b₂ k
          rw [← hidx]
          exact hmem.2
  · show b₁.len + s.length = b₀.len + s.length
    rw [hlen₁]

private theorem appendByteM_room
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {b : BufferState} {x : UInt8} {bs : List UInt8} {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWidth b)
    (hbytes : BufferBytes m b bs) (hroom : b.len < b.cap)
    (h : appendByteM ensure m b x = some (m', b')) :
    m'.WF ∧ BufferWellFormed m' b' ∧ BufferHeapWidth b' ∧
      BufferBytes m' b' (bs ++ [x]) ∧ b'.len = b.len + 1 ∧ b'.cap = b.cap := by
  unfold appendByteM at h
  have hnot : ¬ b.len >= b.cap := by omega
  rw [if_neg hnot] at h
  dsimp only at h
  rw [if_pos hroom] at h
  cases hs : setByte m b b.len x with
  | none =>
      rw [hs] at h
      cases h
  | some r =>
      obtain ⟨m₂, b₂⟩ := r
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hm', hb'⟩ := h
      have hspec := bufferBytes_setByte_append (m₀ := m) (m₁ := m) (m₂ := m₂)
        (b₀ := b) (b₁ := b) (b₂ := b₂) (b' := b') (x := x) (bs := bs)
        hbytes (fun _ _ => rfl) (fun k hk => (hbytes.2 k hk).2)
        hwf hb hbw rfl hroom hs hm'.symm hb'.symm
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
        hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩

theorem appendByte_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {b : BufferState} {x : UInt8} {bs : List UInt8} {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWidth b)
    (hbytes : BufferBytes m b bs) (hneed : b.len + 1 < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure)
    (h : appendByteM ensure m b x = some (m', b')) :
    BufferBytes m' b' (bs ++ [x]) ∧ b'.len = b.len + 1 ∧ b'.cap ≥ b.cap := by
  by_cases hge : b.len >= b.cap
  · unfold appendByteM at h
    rw [if_pos hge] at h
    cases he : ensure m b 1 with
    | none =>
        rw [he] at h
        cases h
    | some r =>
        obtain ⟨m1, b1⟩ := r
        rw [he] at h
        dsimp only at h
        by_cases hlt : b1.len < b1.cap
        · rw [if_pos hlt] at h
          cases hs : setByte m1 b1 b1.len x with
          | none =>
              rw [hs] at h
              cases h
          | some r2 =>
              obtain ⟨m2, b2⟩ := r2
              rw [hs] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hm', hb'⟩ := h
              obtain ⟨hpost, hprefixB, hprefixI, hown, hwidth1, hm1wf⟩ :=
                hEnsure m b 1 m1 b1 hwf hb hbw hneed he
              obtain ⟨hneedLe, hlenEq, hcapLe, hwell1, hstorEq, hid⟩ :=
                hpost hneed hb.lenLeCap hb.inlineCap
              have hspec := bufferBytes_setByte_append (m₀ := m) (m₁ := m1) (m₂ := m2)
                (b₀ := b) (b₁ := b1) (b₂ := b2) (b' := b') (x := x) (bs := bs)
                hbytes hprefixB hprefixI hm1wf hwell1 hwidth1 hlenEq hlt hs hm'.symm hb'.symm
              refine ⟨hspec.2.2.2.1, hspec.2.2.2.2.1, ?_⟩
              rw [hspec.2.2.2.2.2]
              exact hcapLe
        · rw [if_neg hlt] at h
          cases h
  · have hroom : b.len < b.cap := by omega
    have hspec := appendByteM_room ensure hwf hb hbw hbytes hroom h
    refine ⟨hspec.2.2.2.1, hspec.2.2.2.2.1, ?_⟩
    rw [hspec.2.2.2.2.2]
    exact Nat.le_refl b.cap

private theorem setByte_some_of_spanWritable
    {m : Mem} {b : BufferState} {k : Nat} {x : UInt8}
    (hb : BufferWellFormed m b) (hsw : BufferHeapWritable b) (hk : k < b.cap) :
    ∃ r, setByte m b k x = some r := by
  cases hh : b.heap with
  | none =>
      exact ⟨(m, { b with storage := fun j => if j = k then x else b.storage j }),
        by simp [setByte, hh]⟩
  | some p =>
      obtain ⟨hw, hconst⟩ := hsw p hh
      obtain ⟨c, hc, hgen⟩ := hb.heapLive p hh
      have hoff := hb.heapOffset p hh
      have hext := hb.heapExtent p c hh hc hgen
      have hbnd : p.offset + k * p.width + p.width ≤ c.extent := by
        rw [hw, hoff]
        omega
      obtain ⟨m', hstore⟩ := Ptr.writable_store (i := k) (v := x.toNat)
        ⟨hconst, c, hc, hgen, hbnd⟩
      exact ⟨(m', b), by simp [setByte, hh, hstore]⟩

private theorem appendByteM_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {b : BufferState} {x : UInt8}
    (hb : BufferWellFormed m b) (hsw : BufferHeapWritable b) (hroom : b.len < b.cap) :
    ∃ r, appendByteM ensure m b x = some r := by
  unfold appendByteM
  have hnot : ¬ b.len >= b.cap := by omega
  rw [if_neg hnot]
  dsimp only
  rw [if_pos hroom]
  obtain ⟨r, hs⟩ := setByte_some_of_spanWritable (k := b.len) (x := x) hb hsw hroom
  obtain ⟨m', b'⟩ := r
  exact ⟨(m', { b' with len := b.len + 1 }), by simp [hs]⟩

/-! ### `appendByte` refinement -/

def appendByteProc (ensure : Mem → BufferState → Nat → Option (Mem × BufferState)) :
    SourceProc (BufferState × List UInt8 × UInt8) (BufferState × List UInt8) where
  sourceText := appendByteSourceText
  sourceSha256 := appendByteSha256
  pre := fun m x => BufferWellFormed m x.1 ∧ BufferHeapWritable x.1 ∧
    BufferBytes m x.1 x.2.1 ∧ x.1.len < x.1.cap ∧ x.1.cap < 2 ^ 64
  run := fun m x =>
    match appendByteM ensure m x.1 x.2.2 with
    | some (m', b') => .ok (b', x.2.1 ++ [x.2.2]) m'
    | none => .error .noMemory m

def appendByteModel (x : BufferState × List UInt8 × UInt8) : Except DumpsError (List UInt8) :=
  .ok (x.2.1 ++ [x.2.2])

def appendByteObs (y : BufferState × List UInt8) (m' : Mem) (d : List UInt8) : Prop :=
  y.2 = d ∧ BufferBytes m' y.1 d

def appendBytePost (m : Mem) (x : BufferState × List UInt8 × UInt8)
    (y : BufferState × List UInt8) (m' : Mem) : Prop :=
  y.1.len = x.1.len + 1 ∧ y.2 = x.2.1 ++ [x.2.2]

theorem appendByte_refines_pinned
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState)) :
    RefinesWithPin (appendByteProc ensure) appendByteSourceText appendByteSha256
      appendByteModel appendByteObs appendBytePost := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · intro m x hm hpre y m' hrun
    obtain ⟨b, bs, byte⟩ := x
    obtain ⟨hb, hsw, hbytes, hroom, hcaplt⟩ := hpre
    have hbw : BufferHeapWidth b := bufferHeapWidth_of_writable hsw
    cases hsome : appendByteM ensure m b byte with
    | none =>
        simp only [appendByteProc, hsome] at hrun
        cases hrun
    | some r =>
        obtain ⟨m0, b0⟩ := r
        simp only [appendByteProc, hsome] at hrun
        cases hrun
        have hspec := appendByteM_room ensure hm hb hbw hbytes hroom hsome
        exact ⟨bs ++ [byte], rfl, ⟨rfl, hspec.2.2.2.1⟩, hspec.1,
          ⟨hspec.2.2.2.2.1, rfl⟩⟩
  · intro m x hm hpre e m' herr
    obtain ⟨b, bs, byte⟩ := x
    obtain ⟨hb, hsw, hbytes, hroom, hcaplt⟩ := hpre
    obtain ⟨r, hr⟩ := appendByteM_some ensure (x := byte) hb hsw hroom
    obtain ⟨m0, b0⟩ := r
    simp only [appendByteProc, hr] at herr
    cases herr
  · intro m x hm hpre f m' hfault
    obtain ⟨b, bs, byte⟩ := x
    obtain ⟨hb, hsw, hbytes, hroom, hcaplt⟩ := hpre
    obtain ⟨r, hr⟩ := appendByteM_some ensure (x := byte) hb hsw hroom
    obtain ⟨m0, b0⟩ := r
    simp only [appendByteProc, hr] at hfault
    cases hfault

def witnessAppendAlloc : Ptr × Mem := Mem.empty.alloc 512 .zig

def witnessAppendBuf : BufferState :=
  { storage := fun _ => 0, heap := some witnessAppendAlloc.1, owner := none,
    len := 0, cap := 512 }

def witnessAppendMem : Mem := witnessAppendAlloc.2

private theorem witnessAppendBuf_heap {p : Ptr} (hp : witnessAppendBuf.heap = some p) :
    p = witnessAppendAlloc.1 := by
  simp only [witnessAppendBuf] at hp
  exact (Option.some.inj hp).symm

theorem witness_appendByteRefines_nonvacuous :
    (appendByteProc (fun _ _ _ => none)).pre witnessAppendMem
        (witnessAppendBuf, [], 0x41) ∧
      ∃ r : Mem × BufferState,
        (appendByteProc (fun _ _ _ => none)).run witnessAppendMem
            (witnessAppendBuf, [], 0x41) = .ok (r.2, [0x41]) r.1 ∧
        BufferBytes r.1 r.2 [0x41] := by
  have halloc_wf : witnessAppendMem.WF := by
    simpa [witnessAppendMem, witnessAppendAlloc] using Mem.alloc_wf Mem.empty_WF 512 .zig
  have hlive : witnessAppendAlloc.1.Live witnessAppendMem := by
    simpa [witnessAppendMem, witnessAppendAlloc] using Mem.alloc_live Mem.empty 512 .zig
  have hwidth : witnessAppendAlloc.1.width = 1 := by
    simpa [witnessAppendAlloc] using Mem.alloc_ptr_width Mem.empty 512 .zig
  have hconst : witnessAppendAlloc.1.isConst = false := by
    simpa [witnessAppendAlloc] using Mem.alloc_ptr_not_const Mem.empty 512 .zig
  have hoff : witnessAppendAlloc.1.offset = 0 := by
    simpa [witnessAppendAlloc] using Mem.alloc_ptr_offset Mem.empty 512 .zig
  obtain ⟨c, hc, hgen, hext⟩ := Mem.alloc_cell Mem.empty 512 .zig
  have hc_mem : witnessAppendMem.cells witnessAppendAlloc.1.prov.id = some c := by
    simpa [witnessAppendMem, witnessAppendAlloc] using hc
  have hbwf : BufferWellFormed witnessAppendMem witnessAppendBuf := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show witnessAppendBuf.len ≤ witnessAppendBuf.cap
      simp [witnessAppendBuf]
    · show witnessAppendBuf.cap ≥ bufferInlineCap
      simp [witnessAppendBuf, bufferInlineCap]
    · intro p hp
      rw [witnessAppendBuf_heap hp]
      exact hlive
    · intro p hp
      rw [witnessAppendBuf_heap hp]
      exact hoff
    · intro p c' hp hc' hgen'
      rw [witnessAppendBuf_heap hp] at hc' hgen'
      have hceq : c' = c := by
        exact Option.some.inj (hc'.symm.trans hc_mem)
      rw [hceq]
      show witnessAppendBuf.cap ≤ c.extent
      show (512 : Nat) ≤ c.extent
      rw [hext]
      exact Nat.le_refl 512
    · intro p c' hp hc' hgen' k hk
      exfalso
      have hk' : k < witnessAppendBuf.len := hk
      simp only [witnessAppendBuf] at hk'
      exact absurd hk' (Nat.not_lt_zero k)
  have hsw : BufferHeapWritable witnessAppendBuf := by
    intro p hp
    rw [witnessAppendBuf_heap hp]
    exact ⟨hwidth, hconst⟩
  have hbytes : BufferBytes witnessAppendMem witnessAppendBuf [] := by
    refine ⟨?_, ?_⟩
    · simp [witnessAppendBuf]
    · intro k hk
      have hk' : k < witnessAppendBuf.len := hk
      simp only [witnessAppendBuf] at hk'
      exact absurd hk' (Nat.not_lt_zero k)
  have hroom : witnessAppendBuf.len < witnessAppendBuf.cap := by
    show witnessAppendBuf.len < witnessAppendBuf.cap
    simp [witnessAppendBuf]
  have hcaplt : witnessAppendBuf.cap < 2 ^ 64 := by
    show (512 : Nat) < 2 ^ 64
    decide
  have hpre : (appendByteProc (fun _ _ _ => none)).pre witnessAppendMem
      (witnessAppendBuf, [], 0x41) :=
    ⟨hbwf, hsw, hbytes, hroom, hcaplt⟩
  obtain ⟨r, hr⟩ := appendByteM_some (fun _ _ _ => none) (x := 0x41) hbwf hsw hroom
  have hbw : BufferHeapWidth witnessAppendBuf := bufferHeapWidth_of_writable hsw
  have hspec := appendByteM_room (fun _ _ _ => none) (x := 0x41) halloc_wf hbwf hbw hbytes hroom hr
  refine ⟨hpre, r, ?_, ?_⟩
  · simp only [appendByteProc, hr]
    simp
  · exact hspec.2.2.2.1

/-! ### `appendSlice` -/

def appendSliceM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (b : BufferState) (s : List UInt8) : Option (Mem × BufferState) :=
  if s.length = 0 then some (m, b)
  else
    match (if s.length > b.cap - b.len then ensure m b s.length else some (m, b)) with
    | none => none
    | some (m1, b1) => setBytes m1 b1 b1.len s
        |>.map (fun (r : Mem × BufferState) => (r.1, { r.2 with len := b1.len + s.length }))

theorem appendSlice_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {b : BufferState} {s : List UInt8} {bs : List UInt8}
    {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWidth b)
    (hbytes : BufferBytes m b bs) (hneed : b.len + s.length < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure)
    (h : appendSliceM ensure m b s = some (m', b')) :
    BufferBytes m' b' (bs ++ s) ∧ b'.len = b.len + s.length := by
  unfold appendSliceM at h
  by_cases hzero : s.length = 0
  · rw [if_pos hzero] at h
    obtain ⟨hm', hb'⟩ := Prod.mk.inj (Option.some.inj h)
    subst hm'; subst hb'
    have hs0 : s = [] := List.length_eq_zero_iff.mp hzero
    subst hs0
    refine ⟨?_, ?_⟩
    · simpa using hbytes
    · simp [hzero]
  · rw [if_neg hzero] at h
    by_cases hbig : s.length > b.cap - b.len
    · rw [if_pos hbig] at h
      cases he : ensure m b s.length with
      | none =>
          rw [he] at h
          cases h
      | some r =>
          obtain ⟨m1, b1⟩ := r
          rw [he] at h
          dsimp only at h
          cases hs : setBytes m1 b1 b1.len s with
          | none =>
              rw [hs] at h
              cases h
          | some r2 =>
              obtain ⟨m2, b2⟩ := r2
              rw [hs] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hm', hb'⟩ := h
              obtain ⟨hpost, hprefixB, hprefixI, hown, hwidth1, hm1wf⟩ :=
                hEnsure m b s.length m1 b1 hwf hb hbw hneed he
              obtain ⟨hneedLe, hlenEq, hcapLe, hwell1, hstorEq, hid⟩ :=
                hpost hneed hb.lenLeCap hb.inlineCap
              have hspec := bufferBytes_append_after_setBytes (m₀ := m) (m₁ := m1) (m₂ := m2)
                (b₀ := b) (b₁ := b1) (b₂ := b2) (b' := b') (s := s) (bs := bs)
                hbytes hprefixB hprefixI hm1wf hwell1 hwidth1 hlenEq hneedLe hs hm'.symm hb'.symm
              exact hspec
    · rw [if_neg hbig] at h
      dsimp only at h
      cases hs : setBytes m b b.len s with
      | none =>
          rw [hs] at h
          cases h
      | some r2 =>
          obtain ⟨m2, b2⟩ := r2
          rw [hs] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hm', hb'⟩ := h
          have hle : s.length ≤ b.cap - b.len := Nat.le_of_not_gt hbig
          have hcap : b.len + s.length ≤ b.cap := by
            have h' : s.length + b.len ≤ (b.cap - b.len) + b.len :=
              Nat.add_le_add_right hle b.len
            rw [Nat.sub_add_cancel hb.lenLeCap] at h'
            omega
          have hspec := bufferBytes_append_after_setBytes (m₀ := m) (m₁ := m) (m₂ := m2)
            (b₀ := b) (b₁ := b) (b₂ := b2) (b' := b') (s := s) (bs := bs)
            hbytes (fun _ _ => rfl) (fun k hk => (hbytes.2 k hk).2)
            hwf hb hbw rfl hcap hs hm'.symm hb'.symm
          exact hspec

/-! ### `appendInt` -/

def intSpellingD1 (negative : Bool) (magnitude : Nat) : List UInt8 :=
  (if negative then [0x2D] else []) ++ decimalDigitList magnitude

private theorem decimalDigitList_length_le_ten {m : Nat} (hm : m ≤ 2 ^ 32 - 1) :
    (decimalDigitList m).length ≤ 10 := by
  have hlen : (decimalDigitList m).length = (Nat.toDigits 10 m).length := by
    simp [decimalDigitList]
  rw [hlen]
  exact (Nat.length_toDigits_le_iff (b := 10) (n := m) (k := 10) (by decide) (by decide)).mpr (by
    have hlt : (2 : Nat) ^ 32 - 1 < 10 ^ 10 := by decide
    omega)

private theorem intSpellingD1_length_le {negative : Bool} {magnitude : Nat}
    (hm : magnitude ≤ 2 ^ 32 - 1) :
    (intSpellingD1 negative magnitude).length ≤ 12 := by
  unfold intSpellingD1
  rw [List.length_append]
  have hdig := decimalDigitList_length_le_ten hm
  cases negative <;> simp <;> omega

def appendIntM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (b : BufferState) (negative : Bool) (magnitude : Nat) :
    Option (Mem × BufferState) :=
  if magnitude ≤ 2 ^ 32 - 1 then
    match ensure m b 12 with
    | none => none
    | some (m1, b1) =>
        setBytes m1 b1 b1.len (intSpellingD1 negative magnitude)
          |>.map (fun r =>
            (r.1, { r.2 with len := b1.len + (intSpellingD1 negative magnitude).length }))
  else
    match ensure m b (intSpellingD1 negative magnitude).length with
    | none => none
    | some (m1, b1) =>
        setBytes m1 b1 b1.len (intSpellingD1 negative magnitude)
          |>.map (fun r =>
            (r.1, { r.2 with len := b1.len + (intSpellingD1 negative magnitude).length }))

theorem appendInt_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {b : BufferState} {negative : Bool} {magnitude : Nat}
    {bs : List UInt8} {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWidth b)
    (hbytes : BufferBytes m b bs)
    (hneed12 : b.len + 12 < 2 ^ 64)
    (hneedN : b.len + (intSpellingD1 negative magnitude).length < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure)
    (h : appendIntM ensure m b negative magnitude = some (m', b')) :
    BufferBytes m' b' (bs ++ intSpellingD1 negative magnitude) := by
  unfold appendIntM at h
  by_cases hm : magnitude ≤ 2 ^ 32 - 1
  · rw [if_pos hm] at h
    cases he : ensure m b 12 with
    | none =>
        rw [he] at h
        cases h
    | some r =>
        obtain ⟨m1, b1⟩ := r
        rw [he] at h
        dsimp only at h
        cases hs : setBytes m1 b1 b1.len (intSpellingD1 negative magnitude) with
        | none =>
            rw [hs] at h
            cases h
        | some r2 =>
            obtain ⟨m2, b2⟩ := r2
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hm', hb'⟩ := h
            obtain ⟨hpost, hprefixB, hprefixI, hown, hwidth1, hm1wf⟩ :=
              hEnsure m b 12 m1 b1 hwf hb hbw hneed12 he
            obtain ⟨hneedLe, hlenEq, hcapLe, hwell1, hstorEq, hid⟩ :=
              hpost hneed12 hb.lenLeCap hb.inlineCap
            have hlenS := intSpellingD1_length_le (negative := negative) hm
            have hcap : b.len + (intSpellingD1 negative magnitude).length ≤ b1.cap := by
              omega
            have hspec := bufferBytes_append_after_setBytes (m₀ := m) (m₁ := m1) (m₂ := m2)
              (b₀ := b) (b₁ := b1) (b₂ := b2) (b' := b')
              (s := intSpellingD1 negative magnitude) (bs := bs)
              hbytes hprefixB hprefixI hm1wf hwell1 hwidth1 hlenEq hcap hs hm'.symm hb'.symm
            exact hspec.1
  · rw [if_neg hm] at h
    cases he : ensure m b (intSpellingD1 negative magnitude).length with
    | none =>
        rw [he] at h
        cases h
    | some r =>
        obtain ⟨m1, b1⟩ := r
        rw [he] at h
        dsimp only at h
        cases hs : setBytes m1 b1 b1.len (intSpellingD1 negative magnitude) with
        | none =>
            rw [hs] at h
            cases h
        | some r2 =>
            obtain ⟨m2, b2⟩ := r2
            rw [hs] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hm', hb'⟩ := h
            obtain ⟨hpost, hprefixB, hprefixI, hown, hwidth1, hm1wf⟩ :=
              hEnsure m b (intSpellingD1 negative magnitude).length m1 b1 hwf hb hbw hneedN he
            obtain ⟨hneedLe, hlenEq, hcapLe, hwell1, hstorEq, hid⟩ :=
              hpost hneedN hb.lenLeCap hb.inlineCap
            have hspec := bufferBytes_append_after_setBytes (m₀ := m) (m₁ := m1) (m₂ := m2)
              (b₀ := b) (b₁ := b1) (b₂ := b2) (b' := b')
              (s := intSpellingD1 negative magnitude) (bs := bs)
              hbytes hprefixB hprefixI hm1wf hwell1 hwidth1 hlenEq hneedLe hs hm'.symm hb'.symm
            exact hspec.1

/-! ## Reset and deinit -/

def resetB (m : Mem) (b : BufferState) : Mem × BufferState :=
  (m, { b with heap := none, owner := none, len := 0, cap := 512 })

theorem reset_spec {m : Mem} {b : BufferState} (hwf : m.WF) :
    BufferWellFormed (resetB m b).1 (resetB m b).2 ∧
      (resetB m b).2.len = 0 ∧ (resetB m b).2.cap = 512 ∧
      (resetB m b).2.heap = none ∧ (resetB m b).2.owner = none := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, by simp [resetB, bufferInlineCap], rfl, rfl⟩
  · simp [resetB]
  · simp [resetB, bufferInlineCap]
  · intro p hp
    simp [resetB] at hp
  · intro p hp
    simp [resetB] at hp
  · intro p c hp hc hgen
    simp [resetB] at hp
  · intro p c hp hc hgen k hk
    simp [resetB] at hp

def deinitB (freeOp : Mem → Ptr → Mem) (m : Mem) (b : BufferState) : Mem × BufferState :=
  let m1 := if b.owner = none then
      match b.heap with
      | none => m
      | some p => freeOp m p
    else m
  (m1, { b with heap := none, owner := none, len := 0, cap := 512 })

theorem deinitB_obligation {m : Mem} {b : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b)
    (hhealth : ∀ p c, b.heap = some p → m.cells p.prov.id = some c →
      c.gen = p.prov.gen → c.refs = 0 ∧ c.borrows = 0)
    (hfreeOk : ∀ p, b.heap = some p → ∃ m1, m.free? p = .ok m1) :
    BufferDeinitObligation m (deinitB freeOrKeep m b).1 b (deinitB freeOrKeep m b).2 := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro hown p hp
    have hdec : deinitB freeOrKeep m b =
        ((if b.owner = none then
            (match b.heap with
              | none => m
              | some q => freeOrKeep m q)
          else m),
         { b with heap := none, owner := none, len := 0, cap := 512 }) := rfl
    rw [hdec]
    simp only [hown, if_true, hp]
    obtain ⟨m1, hm1⟩ := hfreeOk p hp
    refine ⟨m1, hm1, ?_⟩
    show freeOrKeep m p = m1
    simp [freeOrKeep, hm1]
  · intro hown
    have hdec : deinitB freeOrKeep m b =
        ((if b.owner = none then
            (match b.heap with
              | none => m
              | some q => freeOrKeep m q)
          else m),
         { b with heap := none, owner := none, len := 0, cap := 512 }) := rfl
    rw [hdec]
    simp [hown]

/-! ## Growth capacity arithmetic without a cap premise -/

/-- A successful capacity loop reaches at least the request and never shrinks.
Unlike `growCap_some` this needs no upper bound on the starting capacity: a
start already at or above the request is returned unchanged. -/
theorem growCapAux_some_le {need c c' : Nat} (h : growCapAux need c = some c') :
    need ≤ c' ∧ c ≤ c' := by
  have key : ∀ d, ∀ c, 2 ^ 64 - c = d → growCapAux need c = some c' →
      need ≤ c' ∧ c ≤ c' :=
    fun d => Nat.strongRecOn d (fun d ih c hd h => by
      unfold growCapAux at h
      by_cases hlt : c < need
      · rw [if_pos hlt] at h
        by_cases hz : c = 0
        · rw [if_pos hz] at h
          cases h
        · rw [if_neg hz] at h
          by_cases hm : c * 4 < 2 ^ 64
          · rw [if_pos hm] at h
            obtain ⟨h1, h2⟩ := ih (2 ^ 64 - c * 4) (by omega) (c * 4) rfl h
            exact ⟨h1, by omega⟩
          · rw [if_neg hm] at h
            cases h
      · rw [if_neg hlt] at h
        have hcc : c = c' := Option.some.inj h
        subst hcc
        exact ⟨by omega, Nat.le_refl c⟩)
  exact key (2 ^ 64 - c) c rfl h

theorem growCap_some_le {cap need c : Nat} (h : growCap cap need = some c) :
    need ≤ c ∧ Nat.max cap 8192 ≤ c := by
  have h' : growCapAux need (Nat.max cap 8192) = some c := h
  exact growCapAux_some_le h'

/-! ## Helper facts for the growth paths -/

/-- A grow callback returns a well-formed memory.  The first-grow copy runs on
the grown memory, and `CopyWall`'s clauses take `m.WF` of the memory they are
applied to, so the owner path records this fact for the grow result. -/
def GrowWF (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem)) : Prop :=
  ∀ m0 old len newCap p m1, m0.WF → grow m0 old len newCap = some (p, m1) → m1.WF

private theorem ptr_eq_of_heap {b : BufferState} {p q : Ptr}
    (hp : b.heap = some p) (hq : b.heap = some q) : q = p := by
  rw [hp] at hq
  exact (Option.some.inj hq).symm

private theorem owner_eq_some_of_ne_none {b : BufferState} (h : b.owner ≠ none) :
    ∃ ow, b.owner = some ow := by
  cases ho : b.owner with
  | none => exact absurd ho h
  | some ow => exact ⟨ow, rfl⟩

private theorem ownershipPreserved_of_allocFrame {m m' : Mem} {p : Ptr}
    (h : AllocFrame m m' p) : OwnershipPreserved m m' := by
  intro id c c' hc hc'
  by_cases hid : id = p.prov.id
  · rw [hid, h.fresh] at hc
    cases hc
  · rw [h.others id hid] at hc'
    have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
    rw [hcc]
    exact ⟨rfl, rfl, rfl⟩

private theorem ownershipPreserved_trans_frame {m0 m1 m2 : Mem} {id : AllocId}
    {base len : Nat} (h01 : OwnershipPreserved m0 m1)
    (hfr : Frame m1 m2 id base len) (hlive : m1.cells id ≠ none) :
    OwnershipPreserved m0 m2 := by
  intro j c c' hc hc'
  by_cases hj : j = id
  · subst j
    cases hcell : m1.cells id with
    | none => exact absurd hcell hlive
    | some c1 =>
      obtain ⟨_, _, hown, hrefs, hbrs⟩ := hfr.cell_shape c1 c' hcell hc'
      obtain ⟨hown0, hrefs0, hbrs0⟩ := h01 id c c1 hc hcell
      exact ⟨hown.trans hown0, hrefs.trans hrefs0, hbrs.trans hbrs0⟩
  · have hcell : m2.cells j = m1.cells j := hfr.other_cells j hj
    rw [hcell] at hc'
    exact h01 j c c' hc hc'

private theorem ownershipPreserved_trans_freeOrKeep {m0 m1 : Mem} {p : Ptr}
    (h01 : OwnershipPreserved m0 m1) : OwnershipPreserved m0 (freeOrKeep m1 p) := by
  intro id c c' hc hc'
  cases hf : m1.free? p with
  | ok m' =>
      have hred : freeOrKeep m1 p = m' := by simp [freeOrKeep, hf]
      rw [hred] at hc'
      by_cases hid : id = p.prov.id
      · subst hid
        obtain ⟨_, _, _, _, _, _, _, _, hm'⟩ := Mem.free?_ok_shape hf
        rw [hm'] at hc'
        simp at hc'
      · have hsame : m'.cells id = m1.cells id := Mem.free_other hf hid
        rw [hsame] at hc'
        exact h01 id c c' hc hc'
  | error e =>
      have hred : freeOrKeep m1 p = m1 := by simp [freeOrKeep, hf]
      rw [hred] at hc'
      exact h01 id c c' hc hc'

private theorem writable_of_cell {m : Mem} {p : Ptr} {c : Cell} {k : Nat}
    (hwidth : p.width = 1) (hoff : p.offset = 0) (hcst : p.isConst = false)
    (hc : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hk : k < c.extent) : p.Writable m k := by
  refine ⟨hcst, ?_⟩
  refine ⟨c, hc, hgen, ?_⟩
  show p.offset + k * p.width + p.width ≤ c.extent
  rw [hoff, hwidth]
  omega

private theorem bufferByte_of_heap {m : Mem} {b : BufferState} {p : Ptr} {c : Cell}
    {k : Nat} (hh : b.heap = some p) (hc : m.cells p.prov.id = some c)
    (hgen : c.gen = p.prov.gen) :
    BufferByte m b k = c.bytes (p.offset + k) := by
  simp [BufferByte, hh, hc, hgen]

private theorem bufferByte_of_none {m : Mem} {b : BufferState} {k : Nat}
    (hh : b.heap = none) : BufferByte m b k = b.storage k := by
  simp [BufferByte, hh]

private theorem bufferInit_of_heap {m : Mem} {b : BufferState} {p : Ptr} {c : Cell}
    {k : Nat} (hh : b.heap = some p) (hc : m.cells p.prov.id = some c)
    (hgen : c.gen = p.prov.gen) (hinit : c.init (p.offset + k) = true) :
    BufferInit m b k := by
  simp only [BufferInit, hh]
  exact ⟨c, hc, hgen, hinit⟩

/-! ### Growth facts and the two growth paths -/

/-- Everything the growth postcondition needs except the heap-identity
disjunct: the two growth routes establish these facts first, and the identity
clause is added per route from `GrowIdentity` or `AllocFrame.fresh`. -/
private structure GrowCore (m : Mem) (b : BufferState) (extra : Nat)
    (m' : Mem) (b' : BufferState) : Prop where
  needLe : b.len + extra ≤ b'.cap
  lenEq : b'.len = b.len
  capLe : b.cap ≤ b'.cap
  wellFormed : BufferWellFormed m' b'
  storageEq : ∀ k, k < b.len → b'.storage k = b.storage k
  bytesPrefix : ∀ k, k < b.len → BufferByte m' b' k = BufferByte m b k
  initPrefix : ∀ k, k < b.len → BufferInit m' b' k
  ownership : OwnershipPreserved m m'
  wf : m'.WF

/-- The core facts together with the new span's width and writability, which
the growth routes know from the wall that produced the span. -/
private structure GrowPath (m : Mem) (b : BufferState) (extra : Nat)
    (m' : Mem) (b' : BufferState) : Prop where
  needLe : b.len + extra ≤ b'.cap
  lenEq : b'.len = b.len
  capLe : b.cap ≤ b'.cap
  wellFormed : BufferWellFormed m' b'
  storageEq : ∀ k, k < b.len → b'.storage k = b.storage k
  bytesPrefix : ∀ k, k < b.len → BufferByte m' b' k = BufferByte m b k
  initPrefix : ∀ k, k < b.len → BufferInit m' b' k
  ownership : OwnershipPreserved m m'
  width : BufferHeapWidth b'
  wf : m'.WF
  spanWritable : BufferHeapWritable b'

private theorem growCore_of_path {m : Mem} {b : BufferState} {extra : Nat}
    {m' : Mem} {b' : BufferState} (hp : GrowPath m b extra m' b') :
    GrowCore m b extra m' b' :=
  ⟨hp.needLe, hp.lenEq, hp.capLe, hp.wellFormed, hp.storageEq, hp.bytesPrefix,
    hp.initPrefix, hp.ownership, hp.wf⟩

/-- The heap half of `BufferEnsurePost`: an existing span either keeps its
provenance or moves to a different allocation identity. -/
private def PostIdentity (b b' : BufferState) : Prop :=
  match b.heap, b'.heap with
  | none, none => True
  | none, some _ => True
  | some old, some new => new.prov = old.prov ∨ new.prov.id ≠ old.prov.id
  | some _, none => False

private theorem postIdentity_self (b : BufferState) : PostIdentity b b := by
  unfold PostIdentity
  cases b.heap with
  | none => trivial
  | some q => exact Or.inl rfl

private theorem ensurePost_of_core {m : Mem} {b : BufferState} {extra : Nat}
    {m' : Mem} {b' : BufferState} (hc : GrowCore m b extra m' b')
    (hid : PostIdentity b b') : BufferEnsurePost m b extra m' b' := by
  intro _ _ _
  exact ⟨hc.needLe, hc.lenEq, hc.capLe, hc.wellFormed, hc.storageEq, hid⟩

private theorem ensurePostFull_of_core {m : Mem} {b : BufferState} {extra : Nat}
    {m' : Mem} {b' : BufferState} (hc : GrowCore m b extra m' b')
    (hid : PostIdentity b b') (hwidth : BufferHeapWidth b') :
    BufferEnsurePostFull m b extra m' b' :=
  ⟨ensurePost_of_core hc hid, hc.bytesPrefix, hc.initPrefix, hc.ownership, hwidth, hc.wf⟩

/-- The no-op branch's core facts. -/
private theorem ensureNoopCore {m : Mem} {b : BufferState} {extra : Nat}
    (hwf : m.WF) (hb : BufferWellFormed m b)
    (hneed : b.len + extra < 2 ^ 64) (hfit : b.len + extra ≤ b.cap) :
    GrowCore m b extra m b where
  needLe := hfit
  lenEq := rfl
  capLe := Nat.le_refl b.cap
  wellFormed := hb
  storageEq := fun _ _ => rfl
  bytesPrefix := fun _ _ => rfl
  initPrefix := fun k hk => bufferInit_of_wellFormed hb k hk
  ownership := by
    intro id c c' hc hc'
    have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
    subst hcc
    exact ⟨rfl, rfl, rfl⟩
  wf := hwf

private theorem storeBytesFrom_wf_local {m m' : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    (hwf : m.WF) (h : storeBytesFrom m p k bs = some m') : m'.WF := by
  induction bs generalizing m k with
  | nil =>
      simp only [storeBytesFrom] at h
      cases h
      exact hwf
  | cons b bs ih =>
      simp only [storeBytesFrom] at h
      cases hstep : p.store? m k b.toNat with
      | error e => rw [hstep] at h; cases h
      | ok m1 =>
          simp only [hstep] at h
          exact ih (Ptr.store_wf hwf hstep) h

theorem growWF_growFresh : GrowWF growFresh := by
  intro m0 old len newCap p m1 hwf h
  unfold growFresh at h
  dsimp only at h
  cases hst : storeBytes (m0.alloc newCap .zig).2 (m0.alloc newCap .zig).1
      ((List.range len).map (retainedBytes m0 old)) with
  | none =>
      rw [hst] at h
      cases h
  | some m' =>
      simp only [hst] at h
      obtain ⟨hp, hm⟩ := Prod.mk.inj (Option.some.inj h)
      subst hp; subst hm
      exact storeBytesFrom_wf_local (Mem.alloc_wf hwf newCap .zig) hst

/-! ### The owner regrow path (existing heap span) -/

private theorem ensureRegrowCore
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra newCap : Nat}
    {p q : Ptr} {m1 : Mem}
    (hwf : m.WF) (hb : BufferWellFormed m b)
    (hcaple : b.len + extra ≤ newCap ∧ Nat.max b.cap 8192 ≤ newCap)
    (hcontract : OwnerContract grow release)
    (hframe : GrowFrame grow) (hm1wf : m1.WF)
    (hheap : b.heap = some q)
    (hgrow : grow m b.heap b.len newCap = some (p, m1)) :
    GrowPath m b extra m1 { b with heap := some p, cap := newCap } := by
  obtain ⟨hgl, hpw, hpo, hpc⟩ := hcontract.grow_live m b.heap b.len newCap p m1 hwf hgrow
  obtain ⟨c1, hc1, hgen1⟩ := hgl
  obtain ⟨c0, hc0, hgen0⟩ := hb.heapLive q hheap
  have hcapext : newCap ≤ c1.extent :=
    (hcontract.grow_cap m b.heap b.len newCap p m1 c1 hwf hgrow hc1).2
  have hb'heap : ({ b with heap := some p, cap := newCap } : BufferState).heap = some p := rfl
  have hlenCap : b.len ≤ newCap := by
    have := hcaple.1
    omega
  have hinlineCap : bufferInlineCap ≤ newCap := by
    have h1 : bufferInlineCap ≤ 8192 := by decide
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right b.cap 8192) hcaple.2)
  refine ⟨?_, rfl, ?_, ?_, (fun k _ => rfl), ?_, ?_, ?_, ?_, hm1wf, ?_⟩
  · simpa using hcaple.1
  · exact Nat.le_trans (Nat.le_max_left b.cap 8192) hcaple.2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hlenCap
    · exact hinlineCap
    · intro r hr
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      exact ⟨c1, hc1, hgen1⟩
    · intro r hr
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      exact hpo
    · intro r c hr hc hgen
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      have hcc : c = c1 := Option.some.inj (hc.symm.trans hc1)
      rw [hcc]
      exact hcapext
    · intro r c hr hc hgen k hk
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      have hcc : c = c1 := Option.some.inj (hc.symm.trans hc1)
      rw [hcc]
      exact hframe.init_prefix m b.heap b.len newCap p m1 q c0 c1 k hwf hgrow hheap
        hc0 hc1 hgen0 hgen1 hk
  · intro k hk
    rw [bufferByte_of_heap hb'heap hc1 hgen1, bufferByte_of_heap hheap hc0 hgen0]
    exact hcontract.grow_prefix m b.heap b.len newCap p m1 q c0 c1 k hwf hgrow
      hheap hc0 hc1 hgen0 hgen1 hk
  · intro k hk
    exact bufferInit_of_heap hb'heap hc1 hgen1
      (hframe.init_prefix m b.heap b.len newCap p m1 q c0 c1 k hwf hgrow hheap
        hc0 hc1 hgen0 hgen1 hk)
  · exact hframe.ownership m b.heap b.len newCap p m1 hwf hgrow
  · intro r hr
    have hrp : r = p := ptr_eq_of_heap hb'heap hr
    subst r
    exact hpw
  · intro r hr
    have hrp : r = p := ptr_eq_of_heap hb'heap hr
    subst r
    exact ⟨hpw, hpc⟩

/-! ### The owner first-grow path (inline buffer copied into the new span) -/

private theorem ensureFirstGrowCore
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra newCap : Nat}
    {p : Ptr} {m1 m2 : Mem}
    (hwf : m.WF) (hb : BufferWellFormed m b)
    (hcaple : b.len + extra ≤ newCap ∧ Nat.max b.cap 8192 ≤ newCap)
    (hcontract : OwnerContract grow release)
    (hframe : GrowFrame grow) (hcopy : CopyWall copyOp)
    (hgw : m1.WF)
    (hheap : b.heap = none)
    (hgrow : grow m b.heap b.len newCap = some (p, m1))
    (hcopyok : copyOp m1 b.storage b.len p = some m2) :
    GrowPath m b extra m2 { b with heap := some p, cap := newCap } := by
  obtain ⟨hgl, hpw, hpo, hpc⟩ := hcontract.grow_live m b.heap b.len newCap p m1 hwf hgrow
  obtain ⟨c1, hc1, hgen1⟩ := hgl
  have hcapext : newCap ≤ c1.extent :=
    (hcontract.grow_cap m b.heap b.len newCap p m1 c1 hwf hgrow hc1).2
  have hb'heap : ({ b with heap := some p, cap := newCap } : BufferState).heap = some p := rfl
  have hlenCap : b.len ≤ newCap := by
    have := hcaple.1
    omega
  have hinlineCap : bufferInlineCap ≤ newCap := by
    have h1 : bufferInlineCap ≤ 8192 := by decide
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right b.cap 8192) hcaple.2)
  have hwrite : ∀ k, k < b.len → p.Writable m1 k := by
    intro k hk
    refine writable_of_cell hpw hpo hpc hc1 hgen1 ?_
    omega
  have hfr := hcopy.frame m1 b.storage b.len p m2 hgw hpw hcopyok
  have hm2wf : m2.WF := hcopy.wf m1 b.storage b.len p m2 hgw hpw hcopyok
  have hobs : ∀ k, k < b.len →
      ∃ c, m2.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.bytes (p.offset + k) = b.storage k ∧ c.init (p.offset + k) = true :=
    fun k hk => hcopy.obs m1 b.storage b.len p m2 hgw hpw hwrite hcopyok k hk
  have hlive2 : p.Live m2 := by
    obtain ⟨c', hc', hgen'⟩ := hcopy.dest m1 b.storage b.len p m2 hgw hpw hcopyok c1 hc1
    exact ⟨c', hc', by rw [hgen', hgen1]⟩
  have hcust2 : ∀ c, m2.cells p.prov.id = some c → newCap ≤ c.extent := by
    intro c hc
    obtain ⟨_, hext, _, _, _⟩ := hfr.cell_shape c1 c hc1 hc
    rw [hext]
    exact hcapext
  have hown2 : OwnershipPreserved m m2 := by
    have hstep1 : OwnershipPreserved m m1 := hframe.ownership m b.heap b.len newCap p m1 hwf hgrow
    have hliveCell : m1.cells p.prov.id ≠ none := by
      rw [hc1]
      exact Option.some_ne_none c1
    exact ownershipPreserved_trans_frame hstep1 hfr hliveCell
  refine ⟨?_, rfl, ?_, ?_, (fun k _ => rfl), ?_, ?_, ?_, ?_, hm2wf, ?_⟩
  · simpa using hcaple.1
  · exact Nat.le_trans (Nat.le_max_left b.cap 8192) hcaple.2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hlenCap
    · exact hinlineCap
    · intro r hr
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      exact hlive2
    · intro r hr
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      exact hpo
    · intro r c hr hc hgen
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      exact hcust2 c hc
    · intro r c hr hc hgen k hk
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      obtain ⟨c', hc', hgen', _, hinit'⟩ := hobs k hk
      have hcc : c = c' := Option.some.inj (hc.symm.trans hc')
      rw [hcc]
      exact hinit'
  · intro k hk
    obtain ⟨c', hc', hgen', hbytes', _⟩ := hobs k hk
    rw [bufferByte_of_heap hb'heap hc' hgen', bufferByte_of_none hheap]
    exact hbytes'
  · intro k hk
    obtain ⟨c', hc', hgen', _, hinit'⟩ := hobs k hk
    exact bufferInit_of_heap hb'heap hc' hgen' hinit'
  · exact hown2
  · intro r hr
    have hrp : r = p := ptr_eq_of_heap hb'heap hr
    subst r
    exact hpw
  · intro r hr
    have hrp : r = p := ptr_eq_of_heap hb'heap hr
    subst r
    exact ⟨hpw, hpc⟩

/-! ### The unowned malloc path -/

private theorem ensureMallocCore
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra newCap : Nat}
    {p : Ptr} {m1 m2 m3 : Mem}
    (hwf : m.WF) (hb : BufferWellFormed m b)
    (hcaple : b.len + extra ≤ newCap ∧ Nat.max b.cap 8192 ≤ newCap)
    (hmalloc : MallocWall mallocOp) (hcopy : CopyWall copyOp)
    (hmallocok : mallocOp m newCap = some (p, m1))
    (hcopyok : copyOp m1 (BufferByte m b) b.len p = some m2)
    (hown3 : OwnershipPreserved m m3)
    (hm3p : m3.cells p.prov.id = m2.cells p.prov.id)
    (hm3wf : m3.WF) :
    GrowPath m b extra m3 { b with heap := some p, cap := newCap } := by
  obtain ⟨hmlive, hpw, hpo, hpc⟩ := hmalloc.live m newCap p m1 hwf hmallocok
  obtain ⟨c1, hc1, hgen1⟩ := hmlive
  have hm1wf : m1.WF := hmalloc.wf m newCap p m1 hwf hmallocok
  have hframe1 := hmalloc.frame m newCap p m1 hwf hmallocok
  have hfresh : m.cells p.prov.id = none := hframe1.fresh
  have hcapext : newCap ≤ c1.extent :=
    hmalloc.extent m newCap p m1 c1 hwf hmallocok hc1 hgen1
  have hb'heap : ({ b with heap := some p, cap := newCap } : BufferState).heap = some p := rfl
  have hlenCap : b.len ≤ newCap := by
    have := hcaple.1
    omega
  have hinlineCap : bufferInlineCap ≤ newCap := by
    have h1 : bufferInlineCap ≤ 8192 := by decide
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right b.cap 8192) hcaple.2)
  have hwrite : ∀ k, k < b.len → p.Writable m1 k := by
    intro k hk
    refine writable_of_cell hpw hpo hpc hc1 hgen1 ?_
    omega
  have hfr := hcopy.frame m1 (BufferByte m b) b.len p m2 hm1wf hpw hcopyok
  have hobs : ∀ k, k < b.len →
      ∃ c, m2.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.bytes (p.offset + k) = BufferByte m b k ∧ c.init (p.offset + k) = true :=
    fun k hk => hcopy.obs m1 (BufferByte m b) b.len p m2 hm1wf hpw hwrite hcopyok k hk
  have hlive2 : p.Live m2 := by
    obtain ⟨c', hc', hgen'⟩ :=
      hcopy.dest m1 (BufferByte m b) b.len p m2 hm1wf hpw hcopyok c1 hc1
    exact ⟨c', hc', by rw [hgen', hgen1]⟩
  have hcust2 : ∀ c, m2.cells p.prov.id = some c → newCap ≤ c.extent := by
    intro c hc
    obtain ⟨_, hext, _, _, _⟩ := hfr.cell_shape c1 c hc1 hc
    rw [hext]
    exact hcapext
  refine ⟨?_, rfl, ?_, ?_, (fun k _ => rfl), ?_, ?_, ?_, ?_, hm3wf, ?_⟩
  · simpa using hcaple.1
  · exact Nat.le_trans (Nat.le_max_left b.cap 8192) hcaple.2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hlenCap
    · exact hinlineCap
    · intro r hr
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      obtain ⟨c', hc', hgen'⟩ := hlive2
      exact ⟨c', by rw [hm3p]; exact hc', hgen'⟩
    · intro r hr
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      exact hpo
    · intro r c hr hc hgen
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      rw [hm3p] at hc
      exact hcust2 c hc
    · intro r c hr hc hgen k hk
      have hrp : r = p := ptr_eq_of_heap hb'heap hr
      subst r
      rw [hm3p] at hc
      obtain ⟨c', hc', hgen', _, hinit'⟩ := hobs k hk
      have hcc : c = c' := Option.some.inj (hc.symm.trans hc')
      rw [hcc]
      exact hinit'
  · intro k hk
    obtain ⟨c', hc', hgen', hbytes', _⟩ := hobs k hk
    have hc3 : m3.cells p.prov.id = some c' := by rw [hm3p]; exact hc'
    rw [bufferByte_of_heap hb'heap hc3 hgen']
    exact hbytes'
  · intro k hk
    obtain ⟨c', hc', hgen', _, hinit'⟩ := hobs k hk
    have hc3 : m3.cells p.prov.id = some c' := by rw [hm3p]; exact hc'
    exact bufferInit_of_heap hb'heap hc3 hgen' hinit'
  · exact hown3
  · intro r hr
    have hrp : r = p := ptr_eq_of_heap hb'heap hr
    subst r
    exact hpw
  · intro r hr
    have hrp : r = p := ptr_eq_of_heap hb'heap hr
    subst r
    exact ⟨hpw, hpc⟩

/-! ## The two growth routes -/

private theorem ensureWith_owner_core
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra : Nat} {ow : Nat}
    {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hown : b.owner = some ow)
    (hcontract : OwnerContract grow release) (hframe : GrowFrame grow)
    (hgwf : GrowWF grow) (hcopy : CopyWall copyOp)
    (h : ensureWith grow freeOrKeep mallocOp copyOp m b extra = some (m', b')) :
    GrowCore m b extra m' b' ∧
      (BufferHeapWidth b → BufferHeapWidth b') ∧
      (BufferHeapWritable b → BufferHeapWritable b') ∧
      (GrowIdentity grow → PostIdentity b b') := by
  simp only [ensureWith, hown] at h
  by_cases hover : b.len + extra < 2 ^ 64
  · by_cases hfit : b.len + extra ≤ b.cap
    · rw [if_pos hover, if_pos hfit] at h
      obtain ⟨hm', hb'⟩ := Prod.mk.inj (Option.some.inj h)
      subst hm'; subst hb'
      exact ⟨ensureNoopCore hwf hb hover hfit,
        fun hbw => hbw, fun hs => hs, fun _ => postIdentity_self b⟩
    · rw [if_pos hover, if_neg hfit] at h
      cases hgc : growCap b.cap (b.len + extra) with
      | none => rw [hgc] at h; cases h
      | some newCap =>
        simp only [hgc] at h
        have hcaple := growCap_some_le hgc
        cases hgrow : grow m b.heap b.len newCap with
        | none => rw [hgrow] at h; cases h
        | some r =>
          obtain ⟨p, m1⟩ := r
          simp only [hgrow] at h
          by_cases hheap : b.heap = none
          · rw [if_pos hheap] at h
            cases hcopyok : copyOp m1 b.storage b.len p with
            | none => rw [hcopyok] at h; cases h
            | some m2 =>
              simp only [hcopyok] at h
              obtain ⟨hm', hb'⟩ := Prod.mk.inj (Option.some.inj h)
              rw [← hown] at hb'
              subst hm'; subst hb'
              have hgw : m1.WF := hgwf m b.heap b.len newCap p m1 hwf hgrow
              have hpath := ensureFirstGrowCore grow release copyOp hwf hb hcaple
                hcontract hframe hcopy hgw hheap hgrow hcopyok
              refine ⟨growCore_of_path hpath, fun _ => hpath.width,
                fun _ => hpath.spanWritable, ?_⟩
              · intro _
                unfold PostIdentity
                rw [hheap]
                trivial
          · rw [if_neg hheap] at h
            obtain ⟨hm', hb'⟩ := Prod.mk.inj (Option.some.inj h)
            rw [← hown] at hb'
            subst hm'; subst hb'
            cases hbe : b.heap with
            | none => exact absurd hbe hheap
            | some q =>
              have hm1wf : m1.WF := hgwf m b.heap b.len newCap p m1 hwf hgrow
              have hpath := ensureRegrowCore grow release hwf hb hcaple hcontract
                hframe hm1wf hbe hgrow
              refine ⟨growCore_of_path hpath, fun _ => hpath.width,
                fun _ => hpath.spanWritable, ?_⟩
              · intro hident
                unfold PostIdentity
                rw [hbe]
                exact hident m b.heap b.len newCap p m1 q hwf hgrow hbe
                  (by
                    obtain ⟨c0, hc0, _⟩ := hb.heapLive q hbe
                    rw [hc0]; exact Option.some_ne_none c0)
  · rw [if_neg hover] at h
    cases h

/-! ## Ensure-path theorems and growth facts -/

private theorem ensureWith_unowned_core
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra : Nat} {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hown : b.owner = none)
    (hmalloc : MallocWall mallocOp) (hcopy : CopyWall copyOp)
    (h : ensureWith grow freeOrKeep mallocOp copyOp m b extra = some (m', b')) :
    GrowCore m b extra m' b' ∧
      (BufferHeapWidth b → BufferHeapWidth b') ∧
      (BufferHeapWritable b → BufferHeapWritable b') ∧
      PostIdentity b b' := by
  simp only [ensureWith, hown] at h
  by_cases hover : b.len + extra < 2 ^ 64
  · by_cases hfit : b.len + extra ≤ b.cap
    · rw [if_pos hover, if_pos hfit] at h
      obtain ⟨hm', hb'⟩ := Prod.mk.inj (Option.some.inj h)
      subst hm'; subst hb'
      exact ⟨ensureNoopCore hwf hb hover hfit,
        fun hbw => hbw, fun hs => hs, postIdentity_self b⟩
    · rw [if_pos hover, if_neg hfit] at h
      cases hgc : growCap b.cap (b.len + extra) with
      | none => rw [hgc] at h; cases h
      | some newCap =>
        simp only [hgc] at h
        have hcaple := growCap_some_le hgc
        cases hmallok : mallocOp m newCap with
        | none => rw [hmallok] at h; cases h
        | some r =>
          obtain ⟨p, m1⟩ := r
          simp only [hmallok] at h
          cases hcopyok : copyOp m1 (BufferByte m b) b.len p with
          | none => rw [hcopyok] at h; cases h
          | some m2 =>
            simp only [hcopyok] at h
            have hframe1 := hmalloc.frame m newCap p m1 hwf hmallok
            have hown1 : OwnershipPreserved m m1 := ownershipPreserved_of_allocFrame hframe1
            have hm1wf : m1.WF := hmalloc.wf m newCap p m1 hwf hmallok
            have hml := hmalloc.live m newCap p m1 hwf hmallok
            have hpw : p.width = 1 := hml.2.1
            obtain ⟨c1, hc1, _⟩ := hml.1
            have hliveCell : m1.cells p.prov.id ≠ none := by
              rw [hc1]; exact Option.some_ne_none c1
            have hfr := hcopy.frame m1 (BufferByte m b) b.len p m2 hm1wf hpw hcopyok
            have hm2wf : m2.WF := hcopy.wf m1 (BufferByte m b) b.len p m2 hm1wf hpw hcopyok
            have hown12 : OwnershipPreserved m m2 :=
              ownershipPreserved_trans_frame hown1 hfr hliveCell
            cases hbe : b.heap with
            | none =>
              simp only [hbe] at h
              obtain ⟨hm', hb2'⟩ := Prod.mk.inj (Option.some.inj h)
              rw [← hown] at hb2'
              subst hm'; subst hb2'
              have hpath := ensureMallocCore mallocOp copyOp hwf hb hcaple hmalloc hcopy
                hmallok hcopyok hown12 (m3 := m2) rfl hm2wf
              refine ⟨growCore_of_path hpath, fun _ => hpath.width,
                fun _ => hpath.spanWritable, ?_⟩
              · unfold PostIdentity
                rw [hbe]
                trivial
            | some old =>
              simp only [hbe] at h
              obtain ⟨hm', hb2'⟩ := Prod.mk.inj (Option.some.inj h)
              rw [← hown] at hb2'
              subst hm'; subst hb2'
              have hfresh : m.cells p.prov.id = none := hframe1.fresh
              obtain ⟨c0, hc0, _⟩ := hb.heapLive old hbe
              have hne : p.prov.id ≠ old.prov.id := by
                intro he
                rw [he] at hfresh
                rw [hfresh] at hc0
                cases hc0
              have hfree := freeOrKeep_spec hm2wf (p := old)
              have hm3p : (freeOrKeep m2 old).cells p.prov.id = m2.cells p.prov.id :=
                hfree.2.1 p.prov.id hne
              have hown3 : OwnershipPreserved m (freeOrKeep m2 old) :=
                ownershipPreserved_trans_freeOrKeep hown12
              have hpath := ensureMallocCore mallocOp copyOp hwf hb hcaple hmalloc hcopy
                hmallok hcopyok hown3 hm3p hfree.1
              refine ⟨growCore_of_path hpath, fun _ => hpath.width,
                fun _ => hpath.spanWritable, ?_⟩
              · unfold PostIdentity
                rw [hbe]
                exact Or.inr hne
  · rw [if_neg hover] at h
    cases h

private theorem ensureWith_owner_post
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra : Nat} {ow : Nat}
    {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hown : b.owner = some ow)
    (hcontract : OwnerContract grow release) (hident : GrowIdentity grow)
    (hframe : GrowFrame grow) (hgwf : GrowWF grow) (hcopy : CopyWall copyOp)
    (h : ensureWith grow freeOrKeep mallocOp copyOp m b extra = some (m', b')) :
    BufferEnsurePost m b extra m' b' ∧
      (BufferHeapWidth b → BufferEnsurePostFull m b extra m' b') ∧
      (BufferHeapWritable b → BufferHeapWritable b') := by
  obtain ⟨hcore, hwidth, hspan, hid⟩ :=
    ensureWith_owner_core grow release mallocOp copyOp hwf hb hown hcontract hframe hgwf hcopy h
  exact ⟨ensurePost_of_core hcore (hid hident),
    fun hbw => ensurePostFull_of_core hcore (hid hident) (hwidth hbw),
    hspan⟩

private theorem ensureWith_unowned_post
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra : Nat} {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hown : b.owner = none)
    (hmalloc : MallocWall mallocOp) (hcopy : CopyWall copyOp)
    (h : ensureWith grow freeOrKeep mallocOp copyOp m b extra = some (m', b')) :
    BufferEnsurePost m b extra m' b' ∧
      (BufferHeapWidth b → BufferEnsurePostFull m b extra m' b') ∧
      (BufferHeapWritable b → BufferHeapWritable b') := by
  obtain ⟨hcore, hwidth, hspan, hid⟩ :=
    ensureWith_unowned_core grow release mallocOp copyOp hwf hb hown hmalloc hcopy h
  exact ⟨ensurePost_of_core hcore hid,
    fun hbw => ensurePostFull_of_core hcore hid (hwidth hbw),
    hspan⟩

theorem ensure_owner
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra : Nat} {ow : Nat} {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hown : b.owner = some ow)
    (hcontract : OwnerContract grow release) (hident : GrowIdentity grow)
    (hframe : GrowFrame grow) (hgrowwf : GrowWF grow) (hbw : BufferHeapWidth b)
    (hcopy : CopyWall copyOp)
    (h : ensureWith grow freeOrKeep (fun _ _ => none) copyOp m b extra = some (m', b')) :
    BufferEnsurePost m b extra m' b' ∧
      (BufferHeapWidth b → BufferEnsurePostFull m b extra m' b') := by
  have hp := ensureWith_owner_post grow release (fun _ _ => none) copyOp hwf hb hown
    hcontract hident hframe hgrowwf hcopy h
  exact ⟨hp.1, hp.2.1⟩

theorem ensure_unowned
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra : Nat} {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hown : b.owner = none)
    (hmalloc : MallocWall mallocOp) (hbw : BufferHeapWidth b)
    (hcopy : CopyWall copyOp)
    (h : ensureWith (fun _ _ _ _ => none) freeOrKeep mallocOp copyOp m b extra
        = some (m', b')) :
    BufferEnsurePost m b extra m' b' ∧
      (BufferHeapWidth b → BufferEnsurePostFull m b extra m' b') := by
  have hp := ensureWith_unowned_post (fun _ _ _ _ => none) (fun _ _ => none)
    mallocOp copyOp hwf hb hown hmalloc hcopy h
  exact ⟨hp.1, hp.2.1⟩

theorem bufferEnsureFullTarget
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    (hcontract : OwnerContract grow release) (hident : GrowIdentity grow)
    (hframe : GrowFrame grow) (hgrowwf : GrowWF grow) (hmalloc : MallocWall mallocOp)
    (hcopy : CopyWall copyOp) :
    BufferEnsureFullTarget (ensureWith grow freeOrKeep mallocOp copyOp) := by
  intro m b extra m' b' hwf hb hbw hover h
  by_cases hown : b.owner = none
  · have hp := ensureWith_unowned_post grow release mallocOp copyOp hwf hb hown
      hmalloc hcopy h
    exact hp.2.1 hbw
  · obtain ⟨ow, how⟩ := owner_eq_some_of_ne_none hown
    have hp := ensureWith_owner_post grow release mallocOp copyOp hwf hb how
      hcontract hident hframe hgrowwf hcopy h
    exact hp.2.1 hbw

theorem bufferEnsureTarget
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    (hcontract : OwnerContract grow release) (hident : GrowIdentity grow)
    (hframe : GrowFrame grow) (hgrowwf : GrowWF grow) (hmalloc : MallocWall mallocOp)
    (hcopy : CopyWall copyOp) :
    BufferEnsureTarget (ensureWith grow freeOrKeep mallocOp copyOp) := by
  intro m b extra m' b' hwf hb hover _ _ h
  by_cases hown : b.owner = none
  · have hp := ensureWith_unowned_post grow release mallocOp copyOp hwf hb hown
      hmalloc hcopy h
    exact hp.1
  · obtain ⟨ow, how⟩ := owner_eq_some_of_ne_none hown
    have hp := ensureWith_owner_post grow release mallocOp copyOp hwf hb how
      hcontract hident hframe hgrowwf hcopy h
    exact hp.1

theorem ensureWith_wf
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra : Nat} {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWidth b)
    (hcontract : OwnerContract grow release) (hframe : GrowFrame grow)
    (hgrowwf : GrowWF grow) (hmalloc : MallocWall mallocOp)
    (hcopy : CopyWall copyOp)
    (h : ensureWith grow freeOrKeep mallocOp copyOp m b extra = some (m', b')) :
    m'.WF ∧ BufferWellFormed m' b' ∧ BufferHeapWidth b' := by
  by_cases hown : b.owner = none
  · obtain ⟨hcore, hwidth, _, _⟩ := ensureWith_unowned_core grow release mallocOp copyOp
      hwf hb hown hmalloc hcopy h
    exact ⟨hcore.wf, hcore.wellFormed, hwidth hbw⟩
  · obtain ⟨ow, how⟩ := owner_eq_some_of_ne_none hown
    obtain ⟨hcore, hwidth, _, _⟩ := ensureWith_owner_core grow release mallocOp copyOp
      hwf hb how hcontract hframe hgrowwf hcopy h
    exact ⟨hcore.wf, hcore.wellFormed, hwidth hbw⟩

theorem ensureWith_heapWritable
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (release : Mem → Ptr → Option Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra : Nat} {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b)
    (hcontract : OwnerContract grow release) (hframe : GrowFrame grow)
    (hgrowwf : GrowWF grow) (hmalloc : MallocWall mallocOp) (hcopy : CopyWall copyOp)
    (hsw : BufferHeapWritable b)
    (h : ensureWith grow freeOrKeep mallocOp copyOp m b extra = some (m', b')) :
    BufferHeapWritable b' := by
  by_cases hown : b.owner = none
  · obtain ⟨_, _, hspan, _⟩ := ensureWith_unowned_core grow release mallocOp copyOp
      hwf hb hown hmalloc hcopy h
    exact hspan hsw
  · obtain ⟨ow, how⟩ := owner_eq_some_of_ne_none hown
    obtain ⟨_, _, hspan, _⟩ := ensureWith_owner_core grow release mallocOp copyOp
      hwf hb how hcontract hframe hgrowwf hcopy h
    exact hspan hsw

theorem ensureWith_capBound
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (freeOp : Mem → Ptr → Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra : Nat} {m' : Mem} {b' : BufferState}
    (hcap : b.cap < 2 ^ 64)
    (h : ensureWith grow freeOp mallocOp copyOp m b extra = some (m', b')) :
    b'.cap < 2 ^ 64 := by
  simp only [ensureWith] at h
  by_cases hover : b.len + extra < 2 ^ 64
  · by_cases hfit : b.len + extra ≤ b.cap
    · rw [if_pos hover, if_pos hfit] at h
      obtain ⟨-, hb'⟩ := Prod.mk.inj (Option.some.inj h)
      subst hb'
      exact hcap
    · rw [if_pos hover, if_neg hfit] at h
      cases hgc : growCap b.cap (b.len + extra) with
      | none => rw [hgc] at h; cases h
      | some newCap =>
        simp only [hgc] at h
        have hlt : newCap < 2 ^ 64 := (growCap_some hcap hgc).2.2
        cases hown : b.owner with
        | some ow =>
          simp only [hown] at h
          cases hgrow : grow m b.heap b.len newCap with
          | none => rw [hgrow] at h; cases h
          | some r =>
            obtain ⟨p, m1⟩ := r
            simp only [hgrow] at h
            by_cases hheap : b.heap = none
            · rw [if_pos hheap] at h
              cases hcopyok : copyOp m1 b.storage b.len p with
              | none => rw [hcopyok] at h; cases h
              | some m2 =>
                simp only [hcopyok] at h
                obtain ⟨-, hb'⟩ := Prod.mk.inj (Option.some.inj h)
                subst hb'
                simpa using hlt
            · rw [if_neg hheap] at h
              obtain ⟨-, hb'⟩ := Prod.mk.inj (Option.some.inj h)
              subst hb'
              simpa using hlt
        | none =>
          simp only [hown] at h
          cases hmallok : mallocOp m newCap with
          | none => rw [hmallok] at h; cases h
          | some r =>
            obtain ⟨p, m1⟩ := r
            simp only [hmallok] at h
            cases hcopyok : copyOp m1 (BufferByte m b) b.len p with
            | none => rw [hcopyok] at h; cases h
            | some m2 =>
              simp only [hcopyok] at h
              obtain ⟨-, hb'⟩ := Prod.mk.inj (Option.some.inj h)
              subst hb'
              simpa using hlt
  · rw [if_neg hover] at h
    cases h

theorem ensureWith_success
    (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem))
    (freeOp : Mem → Ptr → Mem)
    (mallocOp : Mem → Nat → Option (Ptr × Mem))
    (copyOp : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem)
    {m : Mem} {b : BufferState} {extra : Nat}
    (hneed : b.len + extra < 2 ^ 64)
    (hgc : ∃ nc, growCap b.cap (b.len + extra) = some nc)
    (hgrow : ∀ m0 old len nc, ∃ r, grow m0 old len nc = some r)
    (hmalloc : ∀ m0 nc, ∃ r, mallocOp m0 nc = some r)
    (hcopy : ∀ m0 src len p, ∃ r, copyOp m0 src len p = some r) :
    ∃ r, ensureWith grow freeOp mallocOp copyOp m b extra = some r := by
  by_cases hfit : b.len + extra ≤ b.cap
  · exact ⟨(m, b), by
      simp only [ensureWith, if_pos hneed, if_pos hfit]⟩
  · obtain ⟨newCap, hgc'⟩ := hgc
    cases hown : b.owner with
    | some ow =>
      obtain ⟨⟨p, m1⟩, hg⟩ := hgrow m b.heap b.len newCap
      by_cases hheap : b.heap = none
      · obtain ⟨m2, hc⟩ := hcopy m1 b.storage b.len p
        exact ⟨(m2, { b with heap := some p, cap := newCap }), by
          simp only [ensureWith, if_pos hneed, if_neg hfit, hgc', hown, hg, if_pos hheap, hc]⟩
      · exact ⟨(m1, { b with heap := some p, cap := newCap }), by
          simp only [ensureWith, if_pos hneed, if_neg hfit, hgc', hown, hg, if_neg hheap]⟩
    | none =>
      obtain ⟨⟨p, m1⟩, hm⟩ := hmalloc m newCap
      obtain ⟨m2, hc⟩ := hcopy m1 (BufferByte m b) b.len p
      exact ⟨(match b.heap with | none => m2 | some old => freeOp m2 old,
              { b with heap := some p, cap := newCap }), by
        simp only [ensureWith, if_pos hneed, if_neg hfit, hgc', hown, hm, hc]⟩

#print axioms growCapAux_spec
#print axioms growCap_some
#print axioms growCapAux_some_le
#print axioms growCap_some_le
#print axioms growWF_growFresh
#print axioms freeOrKeep_spec
#print axioms ensure_noop
#print axioms reset_spec
#print axioms deinitB_obligation
#print axioms ensure_owner
#print axioms ensure_unowned
#print axioms bufferEnsureFullTarget
#print axioms bufferEnsureTarget
#print axioms ensureWith_wf
#print axioms ensureWith_heapWritable
#print axioms ensureWith_capBound
#print axioms ensureWith_success
#print axioms appendByte_spec
#print axioms appendByte_refines_pinned
#print axioms witness_appendByteRefines_nonvacuous
#print axioms appendSlice_spec
#print axioms appendInt_spec

end Zjson.Theory.ZigSubset.Encoder
