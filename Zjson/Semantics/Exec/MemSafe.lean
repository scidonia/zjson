/-
Memory safety over the JSON machines: the reachable-no-memory-fault interface
for the executable core machine, the checked-access predicates the model's
fault queries express, and the lemmas that carry the predicate along a run.

`MemSafe` is stated over an arbitrary reachability relation, so a second
machine instantiates it from its own step relation without a simulation;
`NoMemFault` is its instance at the core `Config`. Nothing here claims safety
for a JSON document, a walk, a writer body, or a compiled program.
-/

import Zjson.Semantics.Exec.Step

namespace Zjson.Semantics.Exec

open Zjson.Core
open Zjson.Semantics.Model

/-! ## The interface -/

/-- `MemSafe reach memBad c`: no state reachable from `c` along `reach` is a
memory-fault terminal, as `memBad` identifies one in the machine's own terms. -/
def MemSafe {C : Type} (reach : C → C → Prop) (memBad : C → Prop) (c : C) : Prop :=
  ∀ c', reach c c' → ¬ memBad c'

/-- A configuration whose control is a memory-fault terminal. -/
def MemFaultTerminal (c : Config) : Prop :=
  ∃ f : MemFault, c.ctrl = .faulted (.mem f)

/-- `c'` is reachable from `c` in finitely many steps. -/
def Reachable (c c' : Config) : Prop := ∃ n : Nat, Steps n c c'

/-- No configuration reachable from `c` is a memory-fault terminal. -/
def NoMemFault (c : Config) : Prop := MemSafe Reachable MemFaultTerminal c

/-! ## Reachability -/

/-- The interface moves across one reachability step when the relation
composes. -/
theorem memSafe_of_reach {C : Type} {reach : C → C → Prop} {memBad : C → Prop}
    (htrans : ∀ a b d : C, reach a b → reach b d → reach a d)
    {c c' : C} (h : MemSafe reach memBad c) (hr : reach c c') :
    MemSafe reach memBad c' := by
  intro c'' hc''
  exact h c'' (htrans c c' c'' hr hc'')

/-- Bounded runs compose. -/
theorem steps_trans {n m : Nat} {a b c : Config}
    (h₁ : Steps n a b) (h₂ : Steps m b c) : Steps (n + m) a c := by
  revert h₂
  induction h₁ with
  | zero =>
      intro h₂
      simpa using h₂
  | succ h _ ih =>
      intro h₂
      simpa only [Nat.succ_add] using Steps.succ h (ih h₂)

/-- Zero-step reachability. -/
theorem reachable_refl (c : Config) : Reachable c c :=
  ⟨0, Steps.zero c⟩

/-- Reachability composes. -/
theorem reachable_trans {a b c : Config}
    (h₁ : Reachable a b) (h₂ : Reachable b c) : Reachable a c := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨n + m, steps_trans hn hm⟩

/-- The predicate is closed under reachability. -/
theorem noMemFault_of_reachable {c c' : Config}
    (h : NoMemFault c) (hr : Reachable c c') : NoMemFault c' := by
  intro d hd
  exact h d (reachable_trans hr hd)

/-! ## Terminals -/

/-- A configuration whose control has completed normally. -/
def NormalTerminal (c : Config) : Prop :=
  c.ctrl = .done ∨ ∃ v : Value, c.ctrl = .ret v

theorem normalTerminal_not_memFault {c : Config} (h : NormalTerminal c) :
    ¬ MemFaultTerminal c := by
  rintro ⟨f, hf⟩
  rcases h with hd | ⟨v, hv⟩
  · rw [hd] at hf
    cases hf
  · rw [hv] at hf
    cases hf

theorem normalTerminal_not_run {c : Config} (h : NormalTerminal c) :
    ¬ ∃ s : Stmt, c.ctrl = .run s := by
  rintro ⟨s, hs⟩
  rcases h with hd | ⟨v, hv⟩
  · rw [hd] at hs
    cases hs
  · rw [hv] at hs
    cases hs

theorem memFaultTerminal_not_run {c : Config} (h : MemFaultTerminal c) :
    ¬ ∃ s : Stmt, c.ctrl = .run s := by
  rintro ⟨s, hs⟩
  obtain ⟨f, hf⟩ := h
  rw [hf] at hs
  cases hs

theorem not_step_of_normalTerminal {c c' : Config} (h : NormalTerminal c) :
    ¬ Step c c' := by
  intro hstep
  exact normalTerminal_not_run h (Step.ctrl_run hstep)

theorem not_step_of_memFaultTerminal {c c' : Config} (h : MemFaultTerminal c) :
    ¬ Step c c' := by
  intro hstep
  exact memFaultTerminal_not_run h (Step.ctrl_run hstep)

/-- `c` reaches a normally completed configuration in finitely many steps. -/
def ReachesNormal (c : Config) : Prop :=
  ∃ n : Nat, ∃ c' : Config, Steps n c c' ∧ NormalTerminal c'

/-- A run that starts at a configuration with no run control has length zero. -/
private theorem steps_eq_zero_of_not_run {k : Nat} {a b : Config}
    (h : ¬ ∃ s : Stmt, a.ctrl = .run s) (hs : Steps k a b) : b = a := by
  revert h
  induction hs with
  | zero => intro _; rfl
  | succ hst _ _ =>
      intro h
      exact absurd (Step.ctrl_run hst) h

/-- Extending a run by `k` steps from the same configuration: the first `i`
steps are a prefix and the remaining `k` steps run from the prefix's end. -/
private theorem steps_split (i k : Nat) :
    ∀ {a b c : Config}, Steps i a b → Steps (i + k) a c → Steps k b c := by
  induction i with
  | zero =>
      intro a b c h₁ h₂
      cases h₁ with
      | zero => simpa using h₂
  | succ i ih =>
      intro a b c h₁ h₂
      rw [Nat.succ_add] at h₂
      cases h₁ with
      | succ hst hs =>
          cases h₂ with
          | succ hst' hs' =>
              have heq : _ = _ := step_deterministic hst hst'
              cases heq
              exact ih hs hs'

/-- A run that reaches a normal terminal never visits a memory-fault terminal.
The proof aligns the two runs by determinism: the shorter prefix is a prefix of
the longer one, and a normal terminal has no step. -/
theorem steps_no_memFaultTerminal {n : Nat} {c c' : Config}
    (hs : Steps n c c') (hn : NormalTerminal c') :
    ∀ {d : Config}, Reachable c d → ¬ MemFaultTerminal d := by
  intro d hreach hbad
  obtain ⟨m, hms⟩ := hreach
  have hnr : ¬ ∃ s : Stmt, c'.ctrl = .run s := normalTerminal_not_run hn
  by_cases hnm : n ≤ m
  · have hms' : Steps (n + (m - n)) c d := by
      rw [Nat.add_sub_of_le hnm]
      exact hms
    have hst : Steps (m - n) c' d := steps_split n (m - n) hs hms'
    have hdc : d = c' := steps_eq_zero_of_not_run hnr hst
    have hnm' : ¬ MemFaultTerminal c' := normalTerminal_not_memFault hn
    rw [← hdc] at hnm'
    exact hnm' hbad
  · have hmn : m ≤ n := by omega
    have hs' : Steps (m + (n - m)) c c' := by
      rw [Nat.add_sub_of_le hmn]
      exact hs
    have hst : Steps (n - m) d c' := steps_split m (n - m) hms hs'
    have hdnr : ¬ ∃ s : Stmt, d.ctrl = .run s := memFaultTerminal_not_run hbad
    have hdc : c' = d := steps_eq_zero_of_not_run hdnr hst
    have hnm' : ¬ MemFaultTerminal c' := normalTerminal_not_memFault hn
    rw [hdc] at hnm'
    exact hnm' hbad

/-- A run that reaches a normal terminal has no memory-fault terminal in it. -/
theorem noMemFault_of_reachesNormal {c : Config} (h : ReachesNormal c) :
    NoMemFault c := by
  obtain ⟨n, c', hs, hn⟩ := h
  intro d hrd
  exact steps_no_memFaultTerminal hs hn hrd

/-! ## Checked accesses -/

/-- A checked slice read at `i` reports no fault. -/
def CheckedRead (s : Slice) (h : Heap) (i : Nat) : Prop := s.readFault? h i = none

/-- A checked slice write at `i` reports no fault. -/
def CheckedWrite (s : Slice) (h : Heap) (i : Nat) : Prop := s.writeFault? h i = none

/-- A checked many-item pointer read at element `i` reports no fault. -/
def CheckedPtrRead (p : PtrDesc) (h : Heap) (i : Nat) : Prop := Ptr.readFault? p h i = none

/-- A checked many-item pointer write at element `i` reports no fault. -/
def CheckedPtrWrite (p : PtrDesc) (h : Heap) (i : Nat) : Prop :=
  Ptr.writeFault? p h i = none

/-- A no-fault slice read query leaves the allocation live; `Slice.read?`
consults the lookup after the fault query. -/
private theorem lookup_of_readFault?_eq_none {s : Slice} {h : Heap} {i : Nat}
    (hf : s.readFault? h i = none) : ∃ a : Alloc, h.lookup s.alloc = some a := by
  cases hl : h.lookup s.alloc with
  | some a => exact ⟨a, rfl⟩
  | none =>
      exfalso
      cases hb : s.boundsFault? h with
      | some f => simp [Slice.readFault?, hb] at hf
      | none =>
          simp only [Slice.readFault?, hb, hl] at hf
          split at hf <;> simp at hf

/-- A no-fault pointer read query leaves the allocation live; `Ptr.read?`
consults the lookup after the fault query. -/
private theorem lookup_of_ptrReadFault?_eq_none {p : PtrDesc} {h : Heap} {i : Nat}
    (hf : Ptr.readFault? p h i = none) : ∃ a : Alloc, h.lookup p.alloc = some a := by
  cases hl : h.lookup p.alloc with
  | some a => exact ⟨a, rfl⟩
  | none => simp [Ptr.readFault?, hl] at hf

theorem checkedRead_iff {s : Slice} {h : Heap} {i : Nat} :
    (∃ b : UInt8, s.read? h i = .ok b) ↔ CheckedRead s h i := by
  constructor
  · rintro ⟨b, hb⟩
    unfold CheckedRead
    cases hf : s.readFault? h i with
    | none => rfl
    | some f => simp [Slice.read?, hf] at hb
  · intro hf
    unfold CheckedRead at hf
    obtain ⟨a, ha⟩ := lookup_of_readFault?_eq_none hf
    exact ⟨a.bytes (s.offset + i), by simp [Slice.read?, hf, ha]⟩

theorem checkedWrite_iff {s : Slice} {h : Heap} {i : Nat} {v : UInt8} :
    (∃ h' : Heap, s.write? h i v = .ok h') ↔ CheckedWrite s h i := by
  constructor
  · rintro ⟨h', hw⟩
    unfold CheckedWrite
    cases hf : s.writeFault? h i with
    | none => rfl
    | some f => simp [Slice.write?, hf] at hw
  · intro hf
    unfold CheckedWrite at hf
    exact ⟨h.setByte s.alloc (s.offset + i) v, by simp [Slice.write?, hf]⟩

theorem checkedPtrRead_iff {p : PtrDesc} {h : Heap} {i : Nat} :
    (∃ n : Nat, Ptr.read? p h i = .ok n) ↔ CheckedPtrRead p h i := by
  constructor
  · rintro ⟨n, hr⟩
    unfold CheckedPtrRead
    cases hf : Ptr.readFault? p h i with
    | none => rfl
    | some f => simp [Ptr.read?, hf] at hr
  · intro hf
    unfold CheckedPtrRead at hf
    obtain ⟨a, ha⟩ := lookup_of_ptrReadFault?_eq_none hf
    exact ⟨Ptr.bytesNat a (p.offset + i * p.elem.bytes) p.elem.bytes, by
      simp [Ptr.read?, hf, ha]⟩

theorem checkedPtrWrite_iff {p : PtrDesc} {h : Heap} {i : Nat} {v : Nat} :
    (∃ h' : Heap, Ptr.write? p h i v = .ok h') ↔ CheckedPtrWrite p h i := by
  constructor
  · rintro ⟨h', hw⟩
    unfold CheckedPtrWrite
    cases hf : Ptr.writeFault? p h i with
    | none => rfl
    | some f => simp [Ptr.write?, hf] at hw
  · intro hf
    unfold CheckedPtrWrite at hf
    exact ⟨Ptr.storeLoop h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0, by
      simp [Ptr.write?, hf]⟩

/-! ## Non-triviality witnesses -/

/-- The empty normal terminal is memory safe: the predicate holds without a
step. -/
example : NoMemFault (⟨[], Heap.empty, .done, []⟩ : Config) :=
  noMemFault_of_reachesNormal
    ⟨0, ⟨[], Heap.empty, .done, []⟩, Steps.zero _, Or.inl rfl⟩

/-- A memory-fault terminal is not memory safe: the predicate can be false, so
it is not the vacuous `True`. -/
example : ¬ NoMemFault (⟨[], Heap.empty, .faulted (.mem .outOfBounds), []⟩ : Config) := by
  intro h
  exact h ⟨[], Heap.empty, .faulted (.mem .outOfBounds), []⟩
    (reachable_refl _) ⟨.outOfBounds, rfl⟩

/-- `memSafe_of_reach` at a relation that composes trivially. -/
example :
    MemSafe (reach := Eq) (memBad := fun _ => False)
      (⟨[], Heap.empty, .done, []⟩ : Config) :=
  memSafe_of_reach (reach := Eq) (memBad := fun _ => False)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ hbad => hbad) rfl

/-- The closure lemma at one reachability step from a safe configuration. -/
example : NoMemFault (⟨[], Heap.empty, .done, []⟩ : Config) :=
  noMemFault_of_reachable
    (noMemFault_of_reachesNormal
      ⟨0, ⟨[], Heap.empty, .done, []⟩, Steps.zero _, Or.inl rfl⟩)
    (reachable_refl _)

/-- The empty normal terminal is reached in zero steps. -/
example : ReachesNormal (⟨[], Heap.empty, .done, []⟩ : Config) :=
  ⟨0, ⟨[], Heap.empty, .done, []⟩, Steps.zero _, Or.inl rfl⟩

/-- A one-step program reaches the normal terminal. -/
example : ReachesNormal (⟨[], Heap.empty, .run (.skip default), []⟩ : Config) :=
  ⟨1, ⟨[], Heap.empty, .done, []⟩,
    Steps.succ (Step.skip [] Heap.empty [] default) (Steps.zero _), Or.inl rfl⟩

/-- The one-step program is memory safe. -/
example : NoMemFault (⟨[], Heap.empty, .run (.skip default), []⟩ : Config) :=
  noMemFault_of_reachesNormal
    ⟨1, ⟨[], Heap.empty, .done, []⟩,
      Steps.succ (Step.skip [] Heap.empty [] default) (Steps.zero _), Or.inl rfl⟩

/-- A writable one-byte slice at index `0` is a checked write. -/
example :
    CheckedWrite (⟨0, 0, 1, .writable⟩ : Slice)
      ⟨fun _ => some ⟨1, fun _ => 0, fun _ => true⟩⟩ 0 := by
  unfold CheckedWrite
  decide

/-- An eight-byte `u64` pointer at element `0` is a checked write. -/
example :
    CheckedPtrWrite (⟨0, 0, .u64, false, true⟩ : PtrDesc)
      ⟨fun _ => some ⟨8, fun _ => 0, fun _ => true⟩⟩ 0 := by
  unfold CheckedPtrWrite
  decide

/-- A read-only slice has no checked read past its length. -/
example :
    ¬ CheckedRead (⟨0, 0, 1, .readOnly⟩ : Slice)
      ⟨fun _ => some ⟨1, fun _ => 0, fun _ => true⟩⟩ 1 := by
  unfold CheckedRead
  decide

/-- The read bridge, right to left, at a live readable byte. -/
example : CheckedRead (⟨0, 0, 1, .writable⟩ : Slice)
    ⟨fun _ => some ⟨1, fun _ => 0, fun _ => true⟩⟩ 0 :=
  checkedRead_iff.mp ⟨0, rfl⟩

/-- The read bridge, left to right, at a live readable byte. -/
example : ∃ b : UInt8,
    Slice.read? (⟨0, 0, 1, .writable⟩ : Slice)
      ⟨fun _ => some ⟨1, fun _ => 0, fun _ => true⟩⟩ 0 = .ok b :=
  checkedRead_iff.mpr (by unfold CheckedRead; decide)

/-- The write bridge, left to right, at a live writable byte. -/
example : ∃ h' : Heap,
    Slice.write? (⟨0, 0, 1, .writable⟩ : Slice)
      ⟨fun _ => some ⟨1, fun _ => 0, fun _ => true⟩⟩ 0 7 = .ok h' :=
  checkedWrite_iff.mpr (by unfold CheckedWrite; decide)

/-- The pointer-read bridge, right to left, at a live initialized element. -/
example : CheckedPtrRead (⟨0, 0, .u64, false, true⟩ : PtrDesc)
    ⟨fun _ => some ⟨8, fun _ => 0, fun _ => true⟩⟩ 0 :=
  checkedPtrRead_iff.mp ⟨0, rfl⟩

/-- The pointer-read bridge, left to right, at a live initialized element. -/
example : ∃ n : Nat,
    Ptr.read? (⟨0, 0, .u64, false, true⟩ : PtrDesc)
      ⟨fun _ => some ⟨8, fun _ => 0, fun _ => true⟩⟩ 0 = .ok n :=
  checkedPtrRead_iff.mpr (by unfold CheckedPtrRead; decide)

/-- The pointer-write bridge, left to right, at a live writable element. -/
example : ∃ h' : Heap,
    Ptr.write? (⟨0, 0, .u64, false, true⟩ : PtrDesc)
      ⟨fun _ => some ⟨8, fun _ => 0, fun _ => true⟩⟩ 0 7 = .ok h' :=
  checkedPtrWrite_iff.mpr (by unfold CheckedPtrWrite; decide)

/-! ## Axiom census -/

#print axioms MemSafe
#print axioms MemFaultTerminal
#print axioms Reachable
#print axioms NoMemFault
#print axioms memSafe_of_reach
#print axioms steps_trans
#print axioms reachable_refl
#print axioms reachable_trans
#print axioms noMemFault_of_reachable
#print axioms NormalTerminal
#print axioms normalTerminal_not_memFault
#print axioms normalTerminal_not_run
#print axioms memFaultTerminal_not_run
#print axioms not_step_of_normalTerminal
#print axioms not_step_of_memFaultTerminal
#print axioms ReachesNormal
#print axioms steps_no_memFaultTerminal
#print axioms noMemFault_of_reachesNormal
#print axioms CheckedRead
#print axioms CheckedWrite
#print axioms CheckedPtrRead
#print axioms CheckedPtrWrite
#print axioms checkedRead_iff
#print axioms checkedWrite_iff
#print axioms checkedPtrRead_iff
#print axioms checkedPtrWrite_iff
