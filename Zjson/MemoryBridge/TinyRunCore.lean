/-
Bounded cache-free `Tiny.run` / `Tiny.value` / `materializeTiny` composition
slice for the tiny builder.

This is a conditional slice, not the full shipped-source client composition.
It exposes the five source method slots (`array`, `object`, `string`,
`number`, `literal`) as cache-free `TinyBuilderState` operations with an
invariant-and-ownership contract, proves the `Tiny.value` first-byte dispatch,
composes `Tiny.run` (`skipWs`, value, `skipWs`, trailing-junk release or
return) into `TinyRunContract`, and derives admissibility of the cache-free
`materializeTiny` wrapper through `tinyMaterializeOpsOfRun_admissible`.

Blockers for closing `zigolean_tiny_materialize`:
* shipped source denotations and body source pins for `Tiny.array`,
  `Tiny.object`, `Tiny.string`/`escapedString`, and `Tiny.number` and their
  full method composition, satisfying `TinyMethodSound` (the only witness
  here is rejection-path-only); standalone helper denotations exist in
  `TinySourcePilot`, but their integration into full method semantics
  remains open;
* the `TinyKeyClientState`/`GlobalKeyCache` state bridge through
  `TinyMethodOps`/`TinyRunCore` and the key-cache lookup/retain/store call
  sites inside `Tiny.string(true)` (`zigolean_tiny_ext.zig:238-245`);
* invoking `zigolean_keycache_begin(n)` (`zigolean_tiny_ext.zig:531`) inside
  `tinyMaterializeCoreOps` (the standalone begin contract is in
  `TinyCoreClient.tinyKeyBegin_contract`);
* recursive item-frame framing around nested `self.value()` calls in
  `Tiny.array`/`Tiny.object`, and the key-store non-empty-frame `hkeep`
  derivation recorded in `TinyCoreClient`.
-/
import Zjson.MemoryBridge.TinyCoreClient
import Zjson.MemoryBridge.TinyLiteralPilot

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Method operation contract -/

/-- The five source method operations of `Tiny.value`. -/
structure TinyMethodOps (S : Singletons) where
  array : TinyBuilderState → TinyResult ObjId × TinyBuilderState
  object : TinyBuilderState → TinyResult ObjId × TinyBuilderState
  string : Bool → TinyBuilderState → TinyResult ObjId × TinyBuilderState
  number : TinyBuilderState → TinyResult ObjId × TinyBuilderState
  literal : TinyBuilderState → TinyResult ObjId × TinyBuilderState

/-- The invariant-and-frame contract for one tiny method at the `value`
dispatch boundary (`st.cur.i < st.cur.n`, empty parent item frame). -/
structure TinyMethodSpec (S : Singletons) (m0 : Mem)
    (op : TinyBuilderState → TinyResult ObjId × TinyBuilderState) : Prop where
  outcome : ∀ st, TinyInvariant S m0 st → st.items = [] →
    st.cur.i < st.cur.n →
      (∃ e : TinySourceError, (op st).1 = .error e) ∨
      ∃ o : ObjId, (op st).1 = .ok o
  frame : ∀ st, TinyInvariant S m0 st → st.items = [] →
    st.cur.i < st.cur.n →
      let st' := (op st).2
      st'.mem = st.mem ∧ st'.doc = st.doc ∧
        st'.cur.n = st.cur.n ∧ st'.cur.bytes = st.cur.bytes ∧
        st'.items = [] ∧ TinyInvariant S m0 st'
  okOwned : ∀ st, TinyInvariant S m0 st → st.items = [] →
    st.cur.i < st.cur.n →
      ∀ o : ObjId, (op st).1 = .ok o →
        o ∈ (op st).2.inv.owned ∧ (op st).2.inv.err = none ∧
          o ∉ (op st).2.inv.errRefs

/-- Method contracts for all builder states and all memory contexts. -/
structure TinyMethodSound (S : Singletons) (ops : TinyMethodOps S) : Prop where
  array_spec : ∀ m0 : Mem, TinyMethodSpec S m0 ops.array
  object_spec : ∀ m0 : Mem, TinyMethodSpec S m0 ops.object
  string_false_spec : ∀ m0 : Mem, TinyMethodSpec S m0 (ops.string false)
  string_true_spec : ∀ m0 : Mem, TinyMethodSpec S m0 (ops.string true)
  number_spec : ∀ m0 : Mem, TinyMethodSpec S m0 ops.number
  literal_spec : ∀ m0 : Mem, TinyMethodSpec S m0 ops.literal

private theorem methodSpec_result {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} {op : TinyBuilderState → TinyResult ObjId × TinyBuilderState}
    (hspec : TinyMethodSpec S m0 op) (hinv : TinyInvariant S m0 st)
    (hitems : st.items = []) (hlt : st.cur.i < st.cur.n) :
    let out := op st
    let st' := out.2
    TinyInvariant S m0 st' ∧
      st'.mem = st.mem ∧ st'.doc = st.doc ∧
      st'.cur.n = st.cur.n ∧ st'.cur.bytes = st.cur.bytes ∧
      st'.items = [] ∧
      ((∃ e : TinySourceError, out.1 = .error e) ∨
        ∃ o : ObjId, out.1 = .ok o) ∧
      (∀ o : ObjId, out.1 = .ok o →
        o ∈ st'.inv.owned ∧ st'.inv.err = none ∧
          o ∉ st'.inv.errRefs ∧ 0 < st'.cur.n) := by
  have hout := hspec.outcome st hinv hitems hlt
  have hframe := hspec.frame st hinv hitems hlt
  obtain ⟨hmem, hdoc, hn, hb, hitems', hinv'⟩ := hframe
  refine ⟨hinv', hmem, hdoc, hn, hb, hitems', hout, ?_⟩
  intro o hok
  obtain ⟨hown, herrNone, herrDisj⟩ :=
    hspec.okOwned st hinv hitems hlt o hok
  refine ⟨hown, herrNone, herrDisj, ?_⟩
  omega

/-! ## `Tiny.value` dispatch -/

/-- `Tiny.value` over the five method operations. -/
def tinyValueStep (S : Singletons) (ops : TinyMethodOps S)
    (st : TinyBuilderState) : TinyResult ObjId × TinyBuilderState :=
  if st.cur.i ≥ st.cur.n then (.error .fallback, st)
  else if st.cur.bytes st.cur.i = 0x7B then ops.object st
  else if st.cur.bytes st.cur.i = 0x5B then ops.array st
  else if st.cur.bytes st.cur.i = 0x22 then ops.string false st
  else if st.cur.bytes st.cur.i = 0x2D ∨
      (0x30 ≤ st.cur.bytes st.cur.i ∧ st.cur.bytes st.cur.i ≤ 0x39) then
    ops.number st
  else if st.cur.bytes st.cur.i = 0x74 ∨
      st.cur.bytes st.cur.i = 0x66 ∨ st.cur.bytes st.cur.i = 0x6E then
    ops.literal st
  else (.error .fallback, st)

theorem tinyValueStep_contract {S : Singletons} {m0 : Mem}
    {ops : TinyMethodOps S} (hsound : TinyMethodSound S ops)
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st)
    (hitems : st.items = []) :
    let out := tinyValueStep S ops st
    let st' := out.2
    TinyInvariant S m0 st' ∧
      st'.mem = st.mem ∧ st'.doc = st.doc ∧
      st'.cur.n = st.cur.n ∧ st'.cur.bytes = st.cur.bytes ∧
      st'.items = [] ∧
      ((∃ e : TinySourceError, out.1 = .error e) ∨
        ∃ o : ObjId, out.1 = .ok o) ∧
      (∀ o : ObjId, out.1 = .ok o →
        o ∈ st'.inv.owned ∧ st'.inv.err = none ∧
          o ∉ st'.inv.errRefs ∧ 0 < st'.cur.n) := by
  unfold tinyValueStep
  by_cases hge : st.cur.i ≥ st.cur.n
  · rw [if_pos hge]
    exact ⟨hinv, rfl, rfl, rfl, rfl, hitems,
      Or.inl ⟨.fallback, rfl⟩, by intro o h; cases h⟩
  · rw [if_neg hge]
    have hlt : st.cur.i < st.cur.n := by omega
    by_cases h1 : st.cur.bytes st.cur.i = 0x7B
    · have h := methodSpec_result (hsound.object_spec m0) hinv hitems hlt
      simpa only [if_pos h1] using h
    · by_cases h2 : st.cur.bytes st.cur.i = 0x5B
      · have h := methodSpec_result (hsound.array_spec m0) hinv hitems hlt
        simpa only [if_neg h1, if_pos h2] using h
      · by_cases h3 : st.cur.bytes st.cur.i = 0x22
        · have h := methodSpec_result (hsound.string_false_spec m0) hinv hitems hlt
          simpa only [if_neg h1, if_neg h2, if_pos h3] using h
        · by_cases h4 : st.cur.bytes st.cur.i = 0x2D ∨
              (0x30 ≤ st.cur.bytes st.cur.i ∧ st.cur.bytes st.cur.i ≤ 0x39)
          · have h := methodSpec_result (hsound.number_spec m0) hinv hitems hlt
            simpa only [if_neg h1, if_neg h2, if_neg h3, if_pos h4] using h
          · by_cases h5 : st.cur.bytes st.cur.i = 0x74 ∨
                st.cur.bytes st.cur.i = 0x66 ∨ st.cur.bytes st.cur.i = 0x6E
            · have h := methodSpec_result (hsound.literal_spec m0) hinv hitems hlt
              simpa only [if_neg h1, if_neg h2, if_neg h3, if_neg h4,
                if_pos h5] using h
            · simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
              exact ⟨hinv, by simp, by simp, by simp, by simp, hitems,
                Or.inl ⟨.fallback, rfl⟩, by intro o h; cases h⟩

/-! ## `Tiny.run` composition -/

/-- `Tiny.run`: skip whitespace, dispatch `value`, skip whitespace, release
and fall back on trailing junk, otherwise return the value. -/
def tinyRunStep (S : Singletons) (ops : TinyMethodOps S)
    (st : TinyBuilderState) : TinyResult ObjId × TinyBuilderState :=
  let st0 := tinySkipWsStep st
  let r := tinyValueStep S ops st0
  match r.1 with
  | .error e => (.error e, r.2)
  | .ok o =>
      let st1 := tinySkipWsStep r.2
      if st1.cur.i = st1.cur.n then (.ok o, st1)
      else
        let st2 := tinyTrailingJunkState st1 o
        (.error .fallback, st2)

theorem tinyRunCore_contract {S : Singletons} {m0 : Mem}
    {ops : TinyMethodOps S} (hsound : TinyMethodSound S ops)
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st)
    (hitems : st.items = []) :
    let out := tinyRunStep S ops st
    TinyRunContract S m0 st out.2 out.1 ∧
      (∀ o : ObjId, out.1 = .ok o →
        o ∈ out.2.inv.owned ∧ out.2.inv.err = none ∧
          o ∉ out.2.inv.errRefs ∧ out.2.items = []) := by
  unfold tinyRunStep
  dsimp only
  let st0 := tinySkipWsStep st
  have h0inv : TinyInvariant S m0 st0 := tinySkipWsStep_invariant hinv
  have h0mem : st0.mem = st.mem := tinySkipWsStep_mem st
  have h0doc : st0.doc = st.doc := tinySkipWsStep_doc st
  have h0n : st0.cur.n = st.cur.n := tinySkipWsStep_curN st
  have h0b : st0.cur.bytes = st.cur.bytes := tinySkipWsStep_curBytes st
  have h0items : st0.items = [] := by
    rw [show st0.items = st.items from tinySkipWsStep_items st, hitems]
  have hv := tinyValueStep_contract hsound h0inv h0items
  dsimp only at hv
  obtain ⟨hinvV, hmemV, hdocV, hnV, hbV, hitemsV, houtV, hokV⟩ := hv
  cases hr : tinyValueStep S ops st0 with
  | mk res stV =>
    rw [hr] at hinvV hmemV hdocV hnV hbV hitemsV houtV hokV
    dsimp only at hinvV hmemV hdocV hnV hbV hitemsV houtV hokV
    cases res with
    | error e =>
      dsimp only
      refine ⟨?_, ?_⟩
      · refine ⟨Or.inl ⟨e, rfl⟩, ?_, ?_, ?_, hinvV⟩
        · rw [hmemV, h0mem]
        · rw [hdocV, h0doc]
        · intro o0 ho0; cases ho0
      · intro o0 ho0; cases ho0
    | ok o =>
      have hownV := (hokV o rfl).1
      have herrV := (hokV o rfl).2.1
      have hposV := (hokV o rfl).2.2.2
      let st1 := tinySkipWsStep stV
      have h1inv : TinyInvariant S m0 st1 := tinySkipWsStep_invariant hinvV
      have h1mem : st1.mem = stV.mem := tinySkipWsStep_mem stV
      have h1doc : st1.doc = stV.doc := tinySkipWsStep_doc stV
      have h1n : st1.cur.n = stV.cur.n := tinySkipWsStep_curN stV
      have h1invEq : st1.inv = stV.inv := tinySkipWsStep_inv stV
      have h1items : st1.items = [] := by
        have h1itemsEq : st1.items = stV.items := tinySkipWsStep_items stV
        rw [h1itemsEq, hitemsV]
      have h1err : st1.inv.err = none := by
        rw [h1invEq, herrV]
      have h1own : o ∈ st1.inv.owned := by
        rw [h1invEq]; exact hownV
      have h1pos : 0 < st1.cur.n := by rw [h1n]; exact hposV
      dsimp only
      by_cases hend : st1.cur.i = st1.cur.n
      · rw [if_pos hend]
        refine ⟨?_, ?_⟩
        · refine ⟨Or.inr ⟨o, rfl⟩, ?_, ?_, ?_, h1inv⟩
          · rw [h1mem, hmemV, h0mem]
          · rw [h1doc, hdocV, h0doc]
          · intro o0 ho0
            rcases h1inv.docReadable 0 h1pos with ⟨cell, hcell, _, _, _⟩
            exact ⟨cell, hcell⟩
        · intro x hx
          injection hx with hxo
          subst hxo
          exact ⟨h1own, h1err, by
            unfold Invocation.errRefs; rw [h1err]; simp, h1items⟩
      · rw [if_neg hend]
        let st2 := tinyTrailingJunkState st1 o
        have hherr : o ∉ st1.inv.errRefs := by
          unfold Invocation.errRefs
          rw [h1err]
          simp
        have h2inv : TinyInvariant S m0 st2 :=
          h1inv.releaseWithEmptyItems h1items h1own hherr
        have h2mem : st2.mem = stV.mem := h1mem
        have h2doc : st2.doc = stV.doc := h1doc
        dsimp only
        refine ⟨?_, ?_⟩
        · refine ⟨Or.inl ⟨.fallback, rfl⟩, ?_, ?_, ?_, h2inv⟩
          · rw [h2mem, hmemV, h0mem]
          · rw [h2doc, hdocV, h0doc]
          · intro o0 ho0; cases ho0
        · intro x hx; cases hx

/-! ## `materializeTiny` admissibility -/

/-- The initial state at the entry of `materializeTiny` over an invocation. -/
def tinyCoreStart (S : Singletons) (inv0 : Invocation)
    (m : Mem) (doc : Ptr) (n : Nat) : TinyBuilderState :=
  { doc := doc
    cur := tinyCursorOfMem m doc n
    inv := inv0
    mem := m
    items := []
    codes := [] }

theorem tinyCoreStart_invariant {S : Singletons} {inv0 : Invocation}
    (hms : Invocation.MultiSafe S inv0) {m : Mem} {doc : Ptr} {n : Nat}
    (hwf : m.WF) (hread : ∀ i, i < n → doc.Readable m i) :
    TinyInvariant S m (tinyCoreStart S inv0 m doc n) := by
  refine ⟨hms, hwf, rfl, hread, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rfl
  · show 0 ≤ n
    omega
  · show ([] : List (Option ObjId)).length ≤ tinyItemCapacity
    simp [tinyItemCapacity]
  · show ([] : List Nat).length ≤ tinyCodeCapacity
    simp [tinyCodeCapacity]
  · intro x
    change ([] : List ObjId).occurs x ≤ _
    have hz : ([] : List ObjId).occurs x = 0 := rfl
    rw [hz]
    exact Nat.zero_le _
  · intro o ho
    simp [tinyCoreStart, slotIds] at ho

/-- The bounded cache-free `materializeTiny` wrapper composed from the
method-sound run. It does not carry key-cache state and does not invoke
`zigolean_keycache_begin(n)`; that wiring remains a closing blocker. -/
def tinyMaterializeCoreOps (S : Singletons) (inv0 : Invocation)
    (ops : TinyMethodOps S) : TinyMaterializeOps :=
  tinyMaterializeOpsOfRun S tinyClearErrorState
    (tinyCoreStart S inv0) (tinyRunStep S ops)

theorem tinyMaterializeCore_admissible {S : Singletons} {inv0 : Invocation}
    (hms : Invocation.MultiSafe S inv0)
    {ops : TinyMethodOps S} (hsound : TinyMethodSound S ops) :
    (tinyMaterializeCoreOps S inv0 ops).Admissible := by
  apply tinyMaterializeOpsOfRun_admissible
  · intro m doc n hwf hread
    exact ⟨tinyCoreStart_invariant hms hwf hread, rfl, rfl⟩
  · intro st
    rfl
  · intro m doc n hwf hread
    let st := tinyCoreStart S inv0 m doc n
    have hinv : TinyInvariant S m st :=
      tinyCoreStart_invariant hms hwf hread
    have hitems : st.items = [] := rfl
    have h := tinyRunCore_contract (m0 := m) hsound hinv hitems
    dsimp only at h
    exact h.1

/-! ## Non-vacuous fallback-method witness -/

private def tinyFallbackOp (_st : TinyBuilderState) :
    TinyResult ObjId × TinyBuilderState :=
  (.error .fallback, _st)

private theorem tinyFallbackOp_spec (S : Singletons) (m0 : Mem) :
    TinyMethodSpec S m0 tinyFallbackOp := by
  refine ⟨?_, ?_, ?_⟩
  · intro st hinv hitems hlt
    exact Or.inl ⟨.fallback, rfl⟩
  · intro st hinv hitems hlt
    exact ⟨rfl, rfl, rfl, rfl, hitems, hinv⟩
  · intro st hinv hitems hlt o h
    cases h

def tinyFallbackMethodOps (S : Singletons) : TinyMethodOps S :=
  { array := tinyFallbackOp
    object := tinyFallbackOp
    string := fun _ => tinyFallbackOp
    number := tinyFallbackOp
    literal := tinyFallbackOp }

theorem tinyFallbackMethodOps_sound (S : Singletons) :
    TinyMethodSound S (tinyFallbackMethodOps S) :=
  ⟨fun _ => tinyFallbackOp_spec S _,
    fun _ => tinyFallbackOp_spec S _,
    fun _ => tinyFallbackOp_spec S _,
    fun _ => tinyFallbackOp_spec S _,
    fun _ => tinyFallbackOp_spec S _,
    fun _ => tinyFallbackOp_spec S _⟩

/-- A rejection-path-only concrete admissible `TinyMaterializeOps` witness for
the bounded cache-free materialize wrapper on the initial singleton
invocation of the literal pilot. Every method returns `.error .fallback`, so
the accepting branch of `Admissible` is not exercised by this witness. -/
theorem witness_tinyMaterializeCore_admissible :
    (tinyMaterializeCoreOps tinySingletons tinyInitialInvocation
      (tinyFallbackMethodOps tinySingletons)).Admissible :=
  tinyMaterializeCore_admissible tinyInitialInvocation_multiSafe
    (tinyFallbackMethodOps_sound tinySingletons)

/-! ## Exact source pins for `Tiny.run` / `Tiny.value` -/

def tinyRunBodySourceText : String :=
  "    fn run(self: *Tiny) TinyError!*PyObject {\n" ++
  "        self.skipWs();\n" ++
  "        const result = try self.value();\n" ++
  "        self.skipWs();\n" ++
  "        if (self.i != self.n) {\n" ++
  "            dom.release(result);\n" ++
  "            return error.Fallback;\n" ++
  "        }\n" ++
  "        return result;\n" ++
  "    }"

def tinyValueDispatchSourceText : String :=
  "    fn value(self: *Tiny) TinyError!*PyObject {\n" ++
  "        const i = self.i;\n" ++
  "        if (i >= self.n) return error.Fallback;\n" ++
  "        return switch (self.doc[@intCast(i)]) {\n" ++
  "            '{' => self.object(),\n" ++
  "            '[' => self.array(),\n" ++
  "            '\"' => self.string(false),\n" ++
  "            '-', '0'...'9' => self.number(),\n" ++
  "            't', 'f', 'n' => self.literal(),\n" ++
  "            else => error.Fallback,\n" ++
  "        };\n" ++
  "    }"

def tinyRunPin : TinySourcePin :=
  { symbol := "Tiny.run"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 115
    endLine := 124
    text := tinyRunBodySourceText }

def tinyValuePin : TinySourcePin :=
  { symbol := "Tiny.value"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 126
    endLine := 137
    text := tinyValueDispatchSourceText }

def tinyRunValueSourcePins : List TinySourcePin := [tinyRunPin, tinyValuePin]

private def tinyRunJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ tinyRunJoinLines xs

private def tinyRunSliceText? (src : String) (startLine endLine : Nat) :
    Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (tinyRunJoinLines seg) else none

#eval do
  for pin in tinyRunValueSourcePins do
    let src ← IO.FS.readFile pin.path
    match tinyRunSliceText? src pin.startLine pin.endLine with
    | none =>
        throw (IO.userError
          s!"tiny run/value source pin range missing: {pin.path}:{pin.startLine}-{pin.endLine} ({pin.symbol})")
    | some actual =>
        if actual != pin.text then
          throw (IO.userError
            s!"tiny run/value source pin text mismatch: {pin.path}:{pin.startLine}-{pin.endLine} ({pin.symbol})")
  IO.println s!"tiny run/value source pins: {tinyRunValueSourcePins.length} rows match exactly"

#print axioms tinyValueStep_contract
#print axioms tinyRunCore_contract
#print axioms tinyCoreStart_invariant
#print axioms tinyMaterializeCore_admissible
#print axioms tinyFallbackMethodOps_sound
#print axioms witness_tinyMaterializeCore_admissible

end Zjson.MemoryBridge
