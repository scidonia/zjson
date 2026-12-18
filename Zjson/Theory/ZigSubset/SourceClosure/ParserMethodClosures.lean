/-
Source-level closure of the shipped `Parser.parseLiteral` and
`Parser.parseLiteralRun` slices (`python/src/zigolean_fused_ext.zig:982-986`
and `:1045-1091`).

`Parser.parseLiteral` checks the literal with the already closed
`SourceClosure.literalAtSource`, writes `self.i = lit.after`, and pushes the
cached singleton through `Fused.pushCached`, whose source semantics, memory and
ownership contract live in `MemoryBridge.FusedDomContracts`.

`Parser.parseLiteralRun` keeps the document, cursor and active stack in
locals, scans the whitespace/comma run between cached literals, publishes
`snk.stack_len` before `Fused.reserve`, retains each cached singleton onto the
stack slot, and restores `snk.stack_len = count` through `errdefer` on any
refusal or reservation failure.  Both source slices are pinned below and
checked against the working file.  The models follow the inspected source
branch structure over `FusedDomState` and the literal word model; the
characteristic theorems give the exact reference outcome, and the contract
theorems record the cursor writes, refusal record, stack extension, occurrence
counts, well-formed memory and `FusedDomInv` preservation.  The witnesses cover
acceptance, root and stack cached pushes, bad-literal refusal, reservation
failure, a comma/whitespace run, and an errdefer publication after a mid-run
refusal.
-/
import Zjson.Theory.ZigSubset.SourceClosure.ParserLiteralClosures
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.CPython.Checks

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option synthInstance.maxSize 4096

namespace Zjson.Theory.ZigSubset.SourceClosure

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.ModelFused

/-! ## Exact source pins -/

/-- Exact text of `Parser.parseLiteral`
(`python/src/zigolean_fused_ext.zig:982-986`),
sha256 `57e58fe2d8434edc99a0a12a3146eb0a07ea4f27a8906373bdca292a6d91398b`. -/
def parseLiteralFusedSourceText : String :=
  "    inline fn parseLiteral(self: *Parser) ScanError!void {\n" ++
  "        const lit = try literalAt(self, self.doc, self.n, self.i);\n" ++
  "        self.i = lit.after;\n" ++
  "        try self.snk.pushCached(lit.obj);\n" ++
  "    }\n"

def parseLiteralFusedSha256 : String :=
  "57e58fe2d8434edc99a0a12a3146eb0a07ea4f27a8906373bdca292a6d91398b"

/-- Exact text of `Parser.parseLiteralRun`
(`python/src/zigolean_fused_ext.zig:1045-1091`),
sha256 `940498845ba879dd010949c57bcdf4cebdf4ccbda1e045e6456f4d323a77793c`. -/
def parseLiteralRunFusedSourceText : String :=
  "    fn parseLiteralRun(self: *Parser) ScanError!void {\n" ++
  "        const d = self.doc;\n" ++
  "        const n = self.n;\n" ++
  "        const snk = self.snk;\n" ++
  "        var stack = snk.stack;\n" ++
  "        var count = snk.stack_len;\n" ++
  "        var i = self.i;\n" ++
  "        // The run is entered from inside an array frame, so every pushed\n" ++
  "        // value belongs on that frame's stack.  The run writes past\n" ++
  "        // `snk.stack_len` and only ever calls `reserve` after publishing that\n" ++
  "        // length, so growth copies the values it already stored; a refusal\n" ++
  "        // publishes the length too, so teardown releases them.\n" ++
  "        errdefer snk.stack_len = count;\n" ++
  "        while (true) {\n" ++
  "            const lit = try literalAt(self, d, n, i);\n" ++
  "            if (count == stack.len) {\n" ++
  "                snk.stack_len = count;\n" ++
  "                try snk.reserve(count + 1);\n" ++
  "                stack = snk.stack;\n" ++
  "            }\n" ++
  "            dom.retainCached(lit.obj);\n" ++
  "            stack[count] = lit.obj;\n" ++
  "            count += 1;\n" ++
  "            i = lit.after;\n" ++
  "\n" ++
  "            var j = i;\n" ++
  "            while (j < n and isWs(d[@intCast(j)])) j += 1;\n" ++
  "            if (j >= n or d[@intCast(j)] != ',') {\n" ++
  "                i = j;\n" ++
  "                break;\n" ++
  "            }\n" ++
  "            var k = j + 1;\n" ++
  "            while (k < n and isWs(d[@intCast(k)])) k += 1;\n" ++
  "            if (k >= n) {\n" ++
  "                i = j;\n" ++
  "                break;\n" ++
  "            }\n" ++
  "            const c = d[@intCast(k)];\n" ++
  "            if (c != 't' and c != 'f' and c != 'n') {\n" ++
  "                i = j;\n" ++
  "                break;\n" ++
  "            }\n" ++
  "            i = k;\n" ++
  "        }\n" ++
  "        snk.stack_len = count;\n" ++
  "        self.i = i;\n" ++
  "    }\n"

def parseLiteralRunFusedSha256 : String :=
  "940498845ba879dd010949c57bcdf4cebdf4ccbda1e045e6456f4d323a77793c"

theorem parseLiteralMethodSource_pin_shape :
    parseLiteralFusedSha256.length = 64 ∧
      parseLiteralRunFusedSha256.length = 64 := by
  decide

#eval do
  let src ← IO.FS.readFile "python/src/zigolean_fused_ext.zig"
  for (name, text) in
      [("Parser.parseLiteral", parseLiteralFusedSourceText),
       ("Parser.parseLiteralRun", parseLiteralRunFusedSourceText)] do
    if text.length == 0 || (src.splitOn text).length ≤ 1 then
      throw (IO.userError s!"parser literal method source pin missing: {name}")

/-! ## Parser refusal and method outcomes -/

/-- The `Refusal` record written by `Parser.fail`. -/
structure ParserRefusal where
  reason : Nat
  offset : Nat
  depth : Bool
deriving Repr, DecidableEq

/-- `self.fail(sink.reason_bad_literal, offset)` overwrites the whole
`Refusal` record with reason 3 and the supplied offset. -/
def badLiteralRefusal (offset : Nat) : ParserRefusal :=
  ⟨3, offset, false⟩

/-- Outcome of a parser method slice: success updates the cursor, sink state,
memory and refusal record; a literal refusal writes the refusal record and
leaves the cursor and sink unchanged; a reservation failure leaves the
reservation state and memory unchanged where it occurs; `outOfFuel` is the
internal model sentinel for an insufficient run fuel. -/
inductive ParseMethodOutcome where
  | ok (cursor : Nat) (st : FusedDomState) (mem : Mem) (refusal : ParserRefusal)
  | refused (cursor : Nat) (st : FusedDomState) (mem : Mem) (refusal : ParserRefusal)
  | noMemory (cursor : Nat) (st : FusedDomState) (mem : Mem) (refusal : ParserRefusal)
  | outOfFuel (cursor : Nat) (st : FusedDomState) (mem : Mem) (refusal : ParserRefusal)

/-! ## `Parser.parseLiteral` source model -/

/-- The source `Parser.parseLiteral` body: validate the literal through
`literalAtSource`; on a bad literal write the refusal record; otherwise write
`self.i = after` and call `Fused.pushCached` with the cached singleton. -/
def parseLiteralSource (A : AllocOp) (bs : Bytes) (start : Nat)
    (st : FusedDomState) (m : Mem) (refusal : ParserRefusal)
    (objTrue objFalse objNull : ObjId) : ParseMethodOutcome :=
  match literalAtSource bs start objTrue objFalse objNull with
  | .badLiteral off => .refused start st m (badLiteralRefusal off)
  | .ok after obj =>
      match FusedPushCachedDenotes A m st obj with
      | .ok st' m' => .ok after st' m' refusal
      | .error _ st' m' => .noMemory after st' m' refusal

/-! ## `Parser.parseLiteralRun` source model -/

/-- Bounded whitespace scan over the document: the source `while (j < n and
isWs(d[j])) j += 1` loop starting at `idx`.  The fuel is the remaining byte
count `bs.size - idx`, so an all-whitespace suffix ends at `bs.size`. -/
def wsScanFromAux (bs : Bytes) (idx : Nat) : Nat → Nat
  | 0 => idx
  | d + 1 =>
      if idx < bs.size ∧
          Zjson.ParserProof.Core.isWsSpace ((bs[idx]?).getD 0).toNat then
        wsScanFromAux bs (idx + 1) d
      else idx

def wsScanFrom (bs : Bytes) (idx : Nat) : Nat :=
  wsScanFromAux bs idx (bs.size - idx)

/-- The source's literal-run push step: when `count == stack.len` publish the
length and call `Fused.reserve(count + 1)`; then retain the cached object and
store it at `stack[count]`. -/
def literalRunPush (A : AllocOp) (m : Mem) (st : FusedDomState)
    (obj : ObjId) : FusedPushResult :=
  if st.base.refs.stack.length = st.base.stackCap then
    match FusedReserveDenotes A m st (st.base.refs.stack.length + 1) with
    | .ok es me =>
        let st1 := retainPushStackState es obj
        .ok st1 (writeStackSlotMem st1 me es.base.refs.stack.length)
    | .fail mf => .error .noMemory st mf
  else
    let st1 := retainPushStackState st obj
    .ok st1 (writeStackSlotMem st1 m st.base.refs.stack.length)

/-- The post-literal whitespace/comma dispatch: continue at the next literal
lead byte when a comma and whitespace precede it, and otherwise stop at the
cursor the array loop expects. -/
inductive LiteralRunStep where
  | cont (next : Nat)
  | stop (cursor : Nat)
deriving Repr, DecidableEq

def literalRunNext (bs : Bytes) (after : Nat) : LiteralRunStep :=
  let j := wsScanFrom bs after
  if _ : j < bs.size ∧ (bs[j]?).getD 0 = 0x2C then
    let k := wsScanFrom bs (j + 1)
    if _ : k < bs.size then
      let c := (bs[k]?).getD 0
      if c = 0x74 ∨ c = 0x66 ∨ c = 0x6E then .cont k
      else .stop j
    else .stop j
  else .stop j

/-- Fuel-indexed source `parseLiteralRun` body. `orig` is the entry cursor
(`self.i`), which is written back only on success; the `errdefer` publication
is represented by the active stack already containing every pushed literal in
the error outcomes. -/
def parseLiteralRunAux (A : AllocOp) (bs : Bytes)
    (objTrue objFalse objNull : ObjId) (orig : Nat) :
    Nat → Nat → FusedDomState → Mem → ParserRefusal → ParseMethodOutcome
  | 0, i, st, m, refusal => .outOfFuel i st m refusal
  | fuel + 1, i, st, m, refusal =>
      match literalAtSource bs i objTrue objFalse objNull with
      | .badLiteral off => .refused orig st m (badLiteralRefusal off)
      | .ok after obj =>
          match literalRunPush A m st obj with
          | .ok st' m' =>
              match literalRunNext bs after with
              | .cont k =>
                  parseLiteralRunAux A bs objTrue objFalse objNull orig
                    fuel k st' m' refusal
              | .stop cursor => .ok cursor st' m' refusal
          | .error _ st' m' => .noMemory orig st' m' refusal

def parseLiteralRunSource (A : AllocOp) (bs : Bytes) (start : Nat)
    (st : FusedDomState) (m : Mem) (refusal : ParserRefusal)
    (objTrue objFalse objNull : ObjId) : ParseMethodOutcome :=
  parseLiteralRunAux A bs objTrue objFalse objNull start
    (bs.size + 1) start st m refusal

/-! ## Literal and cursor helper laws -/

private theorem literalCheck_none_bound (bs : Bytes) (start : Nat) :
    ∀ (e : Nat) (text : List UInt8),
      text ≠ [] → literalCheck bs start e text = none →
      start + e + text.length ≤ bs.size
  | e, [], hne, _ => absurd rfl hne
  | e, b :: t, _, h => by
      unfold literalCheck at h
      cases hb : bs[start + e]? with
      | none => simp [hb] at h
      | some c =>
          have hlt : start + e < bs.size :=
            (ByteString.getElem?_eq_some_iff.mp hb).1
          simp only [hb] at h
          by_cases hc : c = b
          · simp only [if_pos hc] at h
            cases t with
            | nil => simp; omega
            | cons b2 t2 =>
                have ih := literalCheck_none_bound bs start (e + 1)
                  (b2 :: t2) (by simp) h
                simp at ih ⊢
                omega
          · simp [hc] at h

private theorem literalWordSource_ok_facts {bs : Bytes} {start : Nat}
    {text : List UInt8} {word obj after obj' : Nat}
    (hne : text ≠ []) (hlen : text.length < 8)
    (hword : word = Zjson.Theory.ZigSubset.Encoder.littleWord text)
    (h : literalWordSource bs start text word obj = .ok after obj') :
    obj' = obj ∧ after = start + text.length ∧ after ≤ bs.size := by
  have hchar := literalWordSource_characteristic bs start text word obj hlen hword
  rw [hchar] at h
  cases hc : literalCheck bs start 0 text with
  | some off => simp [hc] at h
  | none =>
      have hbound := literalCheck_none_bound bs start 0 text hne hc
      have hbound' : start + text.length ≤ bs.size := by simpa using hbound
      simp only [hc] at h
      cases hb : bs[start + text.length]? with
      | none =>
          simp only [hb] at h
          injection h with hafter hobj
          exact ⟨hobj.symm, hafter.symm, by rw [← hafter]; exact hbound'⟩
      | some c =>
          simp only [hb] at h
          by_cases hr : Zjson.ParserProof.ModelFused.isRunEnd c = true
          · simp only [hr, if_pos] at h
            injection h with hafter hobj
            exact ⟨hobj.symm, hafter.symm, by rw [← hafter]; exact hbound'⟩
          · simp [hr] at h

/-- A successful `literalAtSource` returns one of the three supplied cached
singletons, advances by the 4-byte `null`/`true` or 5-byte `false` keyword, and
leaves the cursor inside the document. -/
theorem literalAtSource_ok_facts {bs : Bytes} {start : Nat}
    {objTrue objFalse objNull after obj : ObjId}
    (h : literalAtSource bs start objTrue objFalse objNull = .ok after obj) :
    (obj = objTrue ∨ obj = objFalse ∨ obj = objNull) ∧
      (after = start + 4 ∨ after = start + 5) ∧
      start < bs.size ∧ after ≤ bs.size := by
  unfold literalAtSource at h
  by_cases ht : bs[start]? = some 0x74
  · rw [if_pos ht] at h
    have hf := literalWordSource_ok_facts
      (text := [0x74, 0x72, 0x75, 0x65]) (word := 0x65757274)
      (obj := objTrue) (by decide) (by decide) (by decide) h
    refine ⟨Or.inl hf.1, Or.inl ?_, ?_, hf.2.2⟩
    · simpa using hf.2.1
    · have h4 : ([0x74, 0x72, 0x75, 0x65] : List UInt8).length = 4 := by decide
      have h1 := hf.2.1
      have h2 := hf.2.2
      omega
  · rw [if_neg ht] at h
    by_cases hf : bs[start]? = some 0x66
    · rw [if_pos hf] at h
      have hl := literalWordSource_ok_facts
        (text := [0x66, 0x61, 0x6C, 0x73, 0x65]) (word := 0x65736C6166)
        (obj := objFalse) (by decide) (by decide) (by decide) h
      refine ⟨Or.inr (Or.inl hl.1), Or.inr ?_, ?_, hl.2.2⟩
      · simpa using hl.2.1
      · have h5 : ([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8).length = 5 := by decide
        have h1 := hl.2.1
        have h2 := hl.2.2
        omega
    · rw [if_neg hf] at h
      have hn := literalWordSource_ok_facts
        (text := [0x6E, 0x75, 0x6C, 0x6C]) (word := 0x6C6C756E)
        (obj := objNull) (by decide) (by decide) (by decide) h
      refine ⟨Or.inr (Or.inr hn.1), Or.inl ?_, ?_, hn.2.2⟩
      · simpa using hn.2.1
      · have h4 : ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8).length = 4 := by decide
        have h1 := hn.2.1
        have h2 := hn.2.2
        omega

theorem literalAtSource_ok_mem {bs : Bytes} {start : Nat}
    {objTrue objFalse objNull after obj : ObjId}
    (h : literalAtSource bs start objTrue objFalse objNull = .ok after obj) :
    obj = objTrue ∨ obj = objFalse ∨ obj = objNull :=
  (literalAtSource_ok_facts h).1

private theorem wsScanAux_ge (bs : Bytes) (idx : Nat) :
    ∀ fuel, idx ≤ wsScanFromAux bs idx fuel
  | 0 => Nat.le_refl idx
  | f + 1 => by
      unfold wsScanFromAux
      split
      · rename_i hcond
        exact Nat.le_trans (Nat.le_succ idx) (wsScanAux_ge bs (idx + 1) f)
      · exact Nat.le_refl idx

theorem wsScanFrom_ge (bs : Bytes) (idx : Nat) : idx ≤ wsScanFrom bs idx :=
  wsScanAux_ge bs idx (bs.size - idx)

private theorem wsScanAux_le (bs : Bytes) (idx : Nat) (h : idx ≤ bs.size) :
    ∀ fuel, wsScanFromAux bs idx fuel ≤ bs.size
  | 0 => h
  | f + 1 => by
      unfold wsScanFromAux
      split
      · rename_i hcond
        exact wsScanAux_le bs (idx + 1) (by omega) f
      · exact h

theorem wsScanFrom_le (bs : Bytes) (idx : Nat) (h : idx ≤ bs.size) :
    wsScanFrom bs idx ≤ bs.size :=
  wsScanAux_le bs idx h (bs.size - idx)

theorem wsScanFrom_step (bs : Bytes) (idx : Nat) (hlt : idx < bs.size) :
    wsScanFrom bs idx =
      if Zjson.ParserProof.Core.isWsSpace ((bs[idx]?).getD 0).toNat then
        wsScanFrom bs (idx + 1)
      else idx := by
  have hidx : bs.size - idx = (bs.size - (idx + 1)) + 1 := by omega
  unfold wsScanFrom
  rw [hidx]
  simp only [wsScanFromAux, hlt, true_and, wsScanFrom]

theorem literalRunNext_cont_facts {bs : Bytes} {after k : Nat}
    (h : literalRunNext bs after = .cont k) :
    after < k ∧ k < bs.size := by
  unfold literalRunNext at h
  dsimp only at h
  split at h
  · rename_i hcomma
    split at h
    · rename_i hk
      split at h
      · rename_i hlead
        injection h with hkEq
        subst k
        have hj : after ≤ wsScanFrom bs after := wsScanFrom_ge bs after
        have hk2 : wsScanFrom bs after + 1 ≤
            wsScanFrom bs (wsScanFrom bs after + 1) :=
          wsScanFrom_ge bs (wsScanFrom bs after + 1)
        exact ⟨by omega, hk⟩
      · cases h
    · cases h
  · cases h

theorem literalRunNext_stop_facts {bs : Bytes} {after cur : Nat}
    (hafter : after ≤ bs.size)
    (h : literalRunNext bs after = .stop cur) :
    after ≤ cur ∧ cur ≤ bs.size := by
  unfold literalRunNext at h
  dsimp only at h
  split at h
  · rename_i hcomma
    split at h
    · rename_i hk
      split at h
      · cases h
      · rename_i hlead
        injection h with hcur
        subst cur
        exact ⟨wsScanFrom_ge bs after, wsScanFrom_le bs after hafter⟩
    · rename_i hk
      injection h with hcur
      subst cur
      exact ⟨wsScanFrom_ge bs after, wsScanFrom_le bs after hafter⟩
  · rename_i hcomma
    injection h with hcur
    subst cur
    exact ⟨wsScanFrom_ge bs after, wsScanFrom_le bs after hafter⟩

/-! ## `Fused.pushCached` summaries over the closed contract -/

/-- Retaining a cached object preserves the exception-reference set. -/
private theorem retainCachedModel_errRefs (s : Invocation) (o : ObjId) :
    (s.retainCachedModel o).errRefs = s.errRefs := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none => rfl
  | some e =>
      by_cases himm : e.immortal = true
      · simp [himm, Invocation.errRefs]
      · simp only [himm, if_false]
        change (s.acquire o).errRefs = s.errRefs
        unfold Invocation.acquire Invocation.errRefs
        rfl

/-- Successful `Fused.pushCached` preserves memory and receiver invariants,
retains the cached object once, leaves frames unchanged, leaves the key cache
and exception references unchanged, and appends the object to the active stack
unless it is the depth-zero root. -/
private theorem pushCached_ok_summary {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (obj : ObjId)
    (hlive : st.base.refs.inv.heap.live obj = true)
    {st' : FusedDomState} {m' : Mem}
    (hok : FusedPushCachedDenotes A m st obj = .ok st' m') :
    m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      st'.base.refs.inv = st.base.refs.inv.retainCachedModel obj ∧
      st'.base.frames = st.base.frames ∧
      ((st.base.frames = [] ∧ st'.base.refs.stack = st.base.refs.stack) ∨
       (st.base.frames ≠ [] ∧
        st'.base.refs.stack = st.base.refs.stack ++ [some obj])) ∧
      st'.base.refs.inv.owned.occurs obj =
        st.base.refs.inv.owned.occurs obj + 1 ∧
      (∀ o, o ≠ obj → st'.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o) ∧
      st'.base.keyCache = st.base.keyCache ∧
      st'.base.refs.inv.errRefs = st.base.refs.inv.errRefs ∧
      (st.base.frames ≠ [] → st'.base.refs.root = st.base.refs.root) := by
  have hpc := Fused_pushCached_contract hA hst obj hlive
  by_cases hf : st.base.frames = []
  · obtain ⟨hden, hinv, hmulti, hroot, hstack, hframes, hoccObj,
      hoccGen⟩ := hpc.1 hf
    rw [hden] at hok
    injection hok with hstEq hmEq
    subst st'
    subst m'
    refine ⟨hst.wf, hinv, hmulti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [retainRootState]
    · simp [retainRootState, hframes]
    · exact Or.inl ⟨hf, by simp [retainRootState, hstack]⟩
    · simpa [retainRootState] using hoccObj
    · intro o ho
      simpa [retainRootState, if_neg ho] using hoccGen o
    · simp [retainRootState]
    · simp [retainRootState, retainCachedModel_errRefs]
    · intro hne; exact absurd hf hne
  · by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · obtain ⟨hden, hwf, hinv, hmulti, hstack, hinvEq, hframes, hoccObj,
        hoccGen, mInline, mHeap⟩ := hpc.2.1 hf hlt
      rw [hden] at hok
      injection hok with hstEq hmEq
      subst st'
      subst m'
      refine ⟨hwf, hinv, hmulti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [retainPushStackState, hinvEq]
      · exact hframes
      · exact Or.inr ⟨hf, hstack⟩
      · simpa [retainPushStackState] using hoccObj
      · intro o ho
        simpa [retainPushStackState, if_neg ho] using hoccGen o
      · simp [retainPushStackState]
      · simp [retainPushStackState, retainCachedModel_errRefs, hinvEq]
      · intro _; rfl
    · have heq : st.base.refs.stack.length = st.base.stackCap := by
        have := hst.valid.2.1
        omega
      cases hEnsure : FusedEnsureDenotes A m st
          (st.base.refs.stack.length + 1) with
      | fail mf =>
          obtain ⟨hmf, hden, -, -, -⟩ :=
            hpc.2.2.1 hf heq |>.2 mf hEnsure
          rw [hden] at hok
          cases hok
      | ok es me =>
          obtain ⟨hden, hwf, hinv, hmulti, hstack, hinvEq, hframes,
            hoccObj, hoccGen, hcap, hon, hptr, hkey, _, _⟩ :=
            hpc.2.2.1 hf heq |>.1 es me hEnsure
          rw [hden] at hok
          injection hok with hstEq hmEq
          subst st'
          subst m'
          have hEns := Fused_ensure_contract (S := S) (A := A) hA
            hst.wf hst (st.base.refs.stack.length + 1)
          rw [hEnsure] at hEns
          obtain ⟨_, _, hEnsRefs, _, _, _, hEnsKey, _, _, _, _⟩ := hEns
          refine ⟨hwf, hinv, hmulti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [retainPushStackState] using hinvEq
          · exact hframes
          · exact Or.inr ⟨hf, hstack⟩
          · simpa [retainPushStackState] using hoccObj
          · intro o ho
            simpa [retainPushStackState, if_neg ho] using hoccGen o
          · simp [retainPushStackState, hEnsKey]
          · simpa [retainPushStackState, retainCachedModel_errRefs,
              hinvEq, hEnsRefs]
          · intro _
            simp [retainPushStackState, hEnsRefs]

private theorem pushCached_error_summary {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (obj : ObjId)
    (hlive : st.base.refs.inv.heap.live obj = true)
    {e : Fail} {st' : FusedDomState} {m' : Mem}
    (herr : FusedPushCachedDenotes A m st obj = .error e st' m') :
    e = .noMemory ∧ m' = m ∧ st' = st :=
  (Fused_pushCached_contract hA hst obj hlive).2.2.2.2 e st' m' herr

private theorem literalRunPush_eq_pushCached {A : AllocOp} {m : Mem}
    {st : FusedDomState} {obj : ObjId}
    (hne : st.base.frames ≠ [])
    (hle : st.base.refs.stack.length ≤ st.base.stackCap) :
    literalRunPush A m st obj = FusedPushCachedDenotes A m st obj := by
  unfold literalRunPush FusedPushCachedDenotes FusedReserveDenotes
  rw [if_neg hne]
  by_cases hlt : st.base.refs.stack.length < st.base.stackCap
  · have heq : ¬ st.base.refs.stack.length = st.base.stackCap := by omega
    rw [if_pos hlt, if_neg heq]
  · have heq : st.base.refs.stack.length = st.base.stackCap := by omega
    rw [if_neg hlt, if_pos heq]
    rfl

private theorem retainCachedModel_live {s : Invocation} {o x : ObjId}
    (h : s.heap.live x = true) :
    (s.retainCachedModel o).heap.live x = true := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none => exact h
  | some e =>
      by_cases himm : e.immortal = true
      · simp [himm]
        exact h
      · simp only [himm, if_false]
        change (s.heap.incRef o).live x = true
        rw [Heap.live_incRef]
        exact h

/-! ## `Parser.parseLiteral` characteristic and contract -/

theorem parseLiteralSource_characteristic (A : AllocOp) (bs : Bytes)
    (start : Nat) (st : FusedDomState) (m : Mem)
    (refusal : ParserRefusal) (objTrue objFalse objNull : ObjId) :
    (∀ off, literalAtSource bs start objTrue objFalse objNull =
        .badLiteral off →
      parseLiteralSource A bs start st m refusal objTrue objFalse objNull =
        .refused start st m (badLiteralRefusal off)) ∧
    (∀ after obj, literalAtSource bs start objTrue objFalse objNull =
        .ok after obj →
      parseLiteralSource A bs start st m refusal objTrue objFalse objNull =
        match FusedPushCachedDenotes A m st obj with
        | .ok st' m' => .ok after st' m' refusal
        | .error _ st' m' => .noMemory after st' m' refusal) := by
  constructor
  · intro off h
    simp [parseLiteralSource, h]
  · intro after obj h
    simp [parseLiteralSource, h]

/-- `Parser.parseLiteral` source contract.  A literal refusal leaves the sink
and memory unchanged and writes reason 3 at the failing offset; a successful
literal writes `self.i = after` and delegates to `Fused.pushCached`, inheriting
the closed push contract's memory, ownership and receiver facts; a reservation
failure leaves the sink and memory unchanged with `self.i` already advanced. -/
theorem parseLiteralSource_contract {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (bs : Bytes) (start : Nat)
    (refusal : ParserRefusal) (objTrue objFalse objNull : ObjId)
    (hStart : start < bs.size)
    (hlive : ∀ after obj,
      literalAtSource bs start objTrue objFalse objNull = .ok after obj →
      st.base.refs.inv.heap.live obj = true) :
    match parseLiteralSource A bs start st m refusal
        objTrue objFalse objNull with
    | .outOfFuel _ _ _ _ => False
    | .refused cur st' m' ref' =>
        cur = start ∧ st' = st ∧ m' = m ∧
        ∃ off, literalAtSource bs start objTrue objFalse objNull =
            .badLiteral off ∧ ref' = badLiteralRefusal off
    | .ok after st' m' ref' =>
        ref' = refusal ∧ m'.WF ∧ FusedDomInv S m' st' ∧
        Invocation.MultiSafe S st'.base.refs.inv ∧
        ∃ obj, literalAtSource bs start objTrue objFalse objNull =
            .ok after obj ∧
          FusedPushCachedDenotes A m st obj = .ok st' m' ∧
          st'.base.refs.inv.owned.occurs obj =
            st.base.refs.inv.owned.occurs obj + 1 ∧
          (∀ o, o ≠ obj → st'.base.refs.inv.owned.occurs o =
            st.base.refs.inv.owned.occurs o) ∧
          st'.base.frames = st.base.frames ∧
          ((st.base.frames = [] ∧ st'.base.refs.stack = st.base.refs.stack) ∨
           (st.base.frames ≠ [] ∧
            st'.base.refs.stack = st.base.refs.stack ++ [some obj]))
    | .noMemory after st' m' ref' =>
        ref' = refusal ∧
        ∃ obj e, literalAtSource bs start objTrue objFalse objNull =
            .ok after obj ∧
          FusedPushCachedDenotes A m st obj = .error e st' m' ∧
          e = .noMemory ∧ st' = st ∧ m' = m := by
  unfold parseLiteralSource
  cases hlit : literalAtSource bs start objTrue objFalse objNull with
  | badLiteral off =>
      dsimp only
      exact ⟨rfl, rfl, rfl, off, rfl, rfl⟩
  | ok after obj =>
      dsimp only
      cases hpush : FusedPushCachedDenotes A m st obj with
      | ok st' m' =>
          dsimp only
          obtain ⟨hwf', hinv', hmulti', hinvEq, hframes', hstackCase,
            hoccObj, hoccOther, _, _, _⟩ :=
            pushCached_ok_summary hA hst obj (hlive after obj hlit) hpush
          exact ⟨rfl, hwf', hinv', hmulti', obj, rfl, hpush, hoccObj,
            hoccOther, hframes', hstackCase⟩
      | error e st' m' =>
          dsimp only
          obtain ⟨he, hm', hst'⟩ :=
            pushCached_error_summary hA hst obj (hlive after obj hlit) hpush
          exact ⟨rfl, obj, e, rfl, hpush, he, hst', hm'⟩

/-! ## `Parser.parseLiteralRun` source contract -/

/-- The literal singleton invariants the run preserves across pushes: every
literal keyword object is live in the invocation heap. -/
def CachedLiteralsLive (st : FusedDomState) (objTrue objFalse objNull : ObjId) :
    Prop :=
  st.base.refs.inv.heap.live objTrue = true ∧
    st.base.refs.inv.heap.live objFalse = true ∧
    st.base.refs.inv.heap.live objNull = true

/-- The common memory/receiver facts of a completed or stopped run. -/
def RunCore (S : Singletons) (st : FusedDomState) (m : Mem)
    (st' : FusedDomState) (m' : Mem) : Prop :=
  m'.WF ∧ FusedDomInv S m' st' ∧
    Invocation.MultiSafe S st'.base.refs.inv ∧
    st'.base.frames = st.base.frames ∧
    st'.base.refs.root = st.base.refs.root ∧
    st'.base.keyCache = st.base.keyCache ∧
    st'.base.refs.inv.errRefs = st.base.refs.inv.errRefs

/-- The run's stack extension and occurrence accounting: the pushed literal
list is appended to the active stack and each pushed object gains one owned
occurrence. -/
def RunPushed (st : FusedDomState) (st' : FusedDomState)
    (pushed : List ObjId) : Prop :=
  st'.base.refs.stack = st.base.refs.stack ++ pushed.map some ∧
    ∀ o, st'.base.refs.inv.owned.occurs o =
      st.base.refs.inv.owned.occurs o + pushed.occurs o

/-- The literal/separator trace of a run, independent of the builder's
reservation outcomes: the visited literal objects and the exact stop cursor or
failing literal offset. -/
inductive LiteralRunTrace where
  | ok (cursor : Nat) (pushed : List ObjId)
  | refused (offset : Nat) (pushed : List ObjId)
  | outOfFuel

def LiteralRunTrace.pushed? : LiteralRunTrace → Option (List ObjId)
  | .ok _ pushed => some pushed
  | .refused _ pushed => some pushed
  | .outOfFuel => none

def literalRunTraceAux (bs : Bytes) (objTrue objFalse objNull : ObjId) :
    Nat → Nat → List ObjId → LiteralRunTrace
  | 0, _, _ => .outOfFuel
  | fuel + 1, i, acc =>
      match literalAtSource bs i objTrue objFalse objNull with
      | .badLiteral off => .refused off acc
      | .ok after obj =>
          let acc' := acc ++ [obj]
          match literalRunNext bs after with
          | .cont k => literalRunTraceAux bs objTrue objFalse objNull fuel k acc'
          | .stop cursor => .ok cursor acc'

private theorem pushCached_live_cached {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (obj : ObjId)
    (hlive : st.base.refs.inv.heap.live obj = true)
    {st' : FusedDomState} {m' : Mem}
    (hok : FusedPushCachedDenotes A m st obj = .ok st' m')
    {objTrue objFalse objNull : ObjId}
    (hc : CachedLiteralsLive st objTrue objFalse objNull) :
    CachedLiteralsLive st' objTrue objFalse objNull := by
  obtain ⟨_, _, _, hinvEq, _, _, _, _⟩ :=
    pushCached_ok_summary hA hst obj hlive hok
  obtain ⟨hT, hF, hN⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hinvEq]; exact retainCachedModel_live hT
  · rw [hinvEq]; exact retainCachedModel_live hF
  · rw [hinvEq]; exact retainCachedModel_live hN

private theorem literalRunTraceAux_notOutOfFuel (bs : Bytes)
    (objTrue objFalse objNull : ObjId) :
    ∀ (fuel i : Nat) (acc : List ObjId),
      bs.size - i + 1 ≤ fuel → i < bs.size →
      literalRunTraceAux bs objTrue objFalse objNull fuel i acc ≠ .outOfFuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro i acc hfuel hi
      omega
  | succ fuel ih =>
      intro i acc hfuel hi
      simp only [literalRunTraceAux]
      cases hlit : literalAtSource bs i objTrue objFalse objNull with
      | badLiteral off => simp
      | ok after obj =>
          dsimp only
          cases hnext : literalRunNext bs after with
          | stop cur => simp
          | cont k =>
              have hiAfter : i < after := by
                rcases (literalAtSource_ok_facts hlit).2.1 with h | h <;> rw [h] <;> omega
              have ⟨hafterK, hkSize⟩ := literalRunNext_cont_facts hnext
              have hfuel' : bs.size - k + 1 ≤ fuel := by omega
              exact ih k (acc ++ [obj]) hfuel' hkSize

private theorem literalRunTraceAux_prefix (bs : Bytes)
    (objTrue objFalse objNull : ObjId) :
    ∀ (fuel i : Nat) (acc : List ObjId) (t : LiteralRunTrace),
      literalRunTraceAux bs objTrue objFalse objNull fuel i acc = t →
      match t with
      | .outOfFuel => True
      | .ok _ pushed => ∃ suffix, pushed = acc ++ suffix
      | .refused _ pushed => ∃ suffix, pushed = acc ++ suffix := by
  intro fuel
  induction fuel with
  | zero =>
      intro i acc t h
      simp only [literalRunTraceAux] at h
      subst h
      trivial
  | succ fuel ih =>
      intro i acc t h
      simp only [literalRunTraceAux] at h
      cases hlit : literalAtSource bs i objTrue objFalse objNull with
      | badLiteral off =>
          simp only [hlit] at h
          subst h
          exact ⟨[], by simp⟩
      | ok after obj =>
          simp only [hlit] at h
          cases hnext : literalRunNext bs after with
          | stop cur =>
              simp only [hnext] at h
              rw [← h]
              exact ⟨[obj], by simp⟩
          | cont k =>
              simp only [hnext] at h
              have hrec := ih k (acc ++ [obj]) t h
              cases t with
              | outOfFuel => trivial
              | ok cur pushed =>
                  obtain ⟨suffix, hsuffix⟩ := hrec
                  exact ⟨[obj] ++ suffix, by rw [hsuffix, List.append_assoc]⟩
              | refused off pushed =>
                  obtain ⟨suffix, hsuffix⟩ := hrec
                  exact ⟨[obj] ++ suffix, by rw [hsuffix, List.append_assoc]⟩
private theorem parseLiteralRunAux_contract {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) (bs : Bytes) (objTrue objFalse objNull : ObjId)
    (orig : Nat) (refusal0 : ParserRefusal) :
    ∀ (fuel i : Nat) (st : FusedDomState) (m : Mem),
      bs.size - i + 1 ≤ fuel →
      i < bs.size →
      FusedDomInv S m st →
      st.base.frames ≠ [] →
      CachedLiteralsLive st objTrue objFalse objNull →
      match parseLiteralRunAux A bs objTrue objFalse objNull orig fuel i st m
          refusal0 with
      | .outOfFuel _ _ _ _ => False
      | .refused cur st' m' ref' =>
          cur = orig ∧ RunCore S st m st' m' ∧
          (∃ off, ref' = badLiteralRefusal off) ∧
          ∃ pushed, RunPushed st st' pushed
      | .ok cur st' m' ref' =>
          cur ≤ bs.size ∧ ref' = refusal0 ∧ RunCore S st m st' m' ∧
          ∃ pushed, RunPushed st st' pushed
      | .noMemory cur st' m' ref' =>
          cur = orig ∧ ref' = refusal0 ∧ RunCore S st m st' m' ∧
          ∃ pushed, RunPushed st st' pushed := by
  intro fuel
  induction fuel with
  | zero =>
      intro i st m hfuel hi hst hne hlive
      omega
  | succ fuel ih =>
      intro i st m hfuel hi hst hne hlive
      simp only [parseLiteralRunAux]
      cases hlit : literalAtSource bs i objTrue objFalse objNull with
      | badLiteral off =>
          dsimp only
          refine ⟨rfl, ⟨hst.wf, hst, hst.valid.1.1, rfl, rfl, rfl, rfl⟩,
            ⟨off, rfl⟩, ⟨[], ?_⟩⟩
          simp [RunPushed, List.occurs]
      | ok after obj =>
          obtain ⟨hobjs, hafterLens, hiSize, hafterLe⟩ :=
            literalAtSource_ok_facts hlit
          have hliveObj : st.base.refs.inv.heap.live obj = true := by
            rcases hobjs with rfl | rfl | rfl
            · exact hlive.1
            · exact hlive.2.1
            · exact hlive.2.2
          have hpushDen : literalRunPush A m st obj =
              FusedPushCachedDenotes A m st obj :=
            literalRunPush_eq_pushCached hne hst.valid.2.1
          dsimp only
          rw [hpushDen]
          cases hpush : FusedPushCachedDenotes A m st obj with
          | error e st' m' =>
              obtain ⟨he, hmEq, hstEq⟩ :=
                pushCached_error_summary hA hst obj hliveObj hpush
              dsimp only
              refine ⟨rfl, rfl, ?_, ⟨[], ?_⟩⟩
              · rw [hstEq, hmEq]
                exact ⟨hst.wf, hst, hst.valid.1.1, rfl, rfl, rfl, rfl⟩
              · simp [RunPushed, hstEq, List.occurs]
          | ok st' m' =>
              obtain ⟨hwf', hinv', hmulti', hinvEq, hframes',
                hstackCase, hoccObj, hoccOther, hkcEq, herrEq,
                hrootImp⟩ :=
                pushCached_ok_summary hA hst obj hliveObj hpush
              have hlive' := pushCached_live_cached hA hst obj hliveObj hpush hlive
              have hstackAppend : st'.base.refs.stack =
                  st.base.refs.stack ++ [some obj] := by
                rcases hstackCase with ⟨hfEmpty, _⟩ | ⟨-, hstack⟩
                · exact absurd hfEmpty hne
                · exact hstack
              have hoccAll : ∀ o, st'.base.refs.inv.owned.occurs o =
                  st.base.refs.inv.owned.occurs o + ([obj] : List ObjId).occurs o := by
                intro o
                by_cases ho : o = obj
                · rw [ho]
                  have hone : ([obj] : List ObjId).occurs obj = 1 := by
                    rw [List.occurs_cons]; simp [List.occurs]
                  rw [hoccObj, hone]
                · have hbo : obj ≠ o := fun h => ho h.symm
                  have hsingle : ([obj] : List ObjId).occurs o = (if obj = o then 1 else 0) := by
                    rw [List.occurs_cons]; simp [List.occurs]
                  have hzero : ([obj] : List ObjId).occurs o = 0 := by
                    rw [hsingle]; simp [hbo]
                  rw [hzero, Nat.add_zero]
                  exact hoccOther o ho
              have hcore1 : RunCore S st m st' m' :=
                ⟨hwf', hinv', hmulti', hframes', hrootImp hne,
                  hkcEq, herrEq⟩
              have hpushed1 : RunPushed st st' [obj] :=
                ⟨hstackAppend, hoccAll⟩
              dsimp only
              cases hnext : literalRunNext bs after with
              | stop cur =>
                  obtain ⟨hafterCur, hcurLe⟩ :=
                    literalRunNext_stop_facts hafterLe hnext
                  dsimp only
                  refine ⟨hcurLe, rfl, hcore1, ⟨[obj], hpushed1⟩⟩
              | cont k =>
                  have ⟨hafterK, hkSize⟩ :=
                    literalRunNext_cont_facts hnext
                  have hiAfter : i < after := by
                    rcases hafterLens with h | h
                    · rw [h]; omega
                    · rw [h]; omega
                  have hiK : i < k := by omega
                  have hfuel' : bs.size - k + 1 ≤ fuel := by omega
                  have hne' : st'.base.frames ≠ [] := by
                    rw [hframes']; exact hne
                  have hrec := ih k st' m' hfuel' hkSize hinv' hne' hlive'
                  dsimp only
                  cases hres : parseLiteralRunAux A bs objTrue objFalse objNull
                      orig fuel k st' m' refusal0 with
                  | outOfFuel _ _ _ _ =>
                      have hfalse : False := by simpa only [hres] using hrec
                      exact hfalse
                  | ok cur st2 m2 ref2 =>
                      simp only [hres] at hrec
                      obtain ⟨hcurLe, href2, hcore2, ⟨pushed2, hpushed2⟩⟩ := hrec
                      dsimp only
                      obtain ⟨hstack2, hocc2⟩ := hpushed2
                      refine ⟨hcurLe, href2, ?_, ⟨obj :: pushed2, ?_⟩⟩
                      · exact ⟨hcore2.1, hcore2.2.1, hcore2.2.2.1,
                          hcore2.2.2.2.1.trans hframes',
                          hcore2.2.2.2.2.1.trans (hrootImp hne),
                          hcore2.2.2.2.2.2.1.trans hkcEq,
                          hcore2.2.2.2.2.2.2.trans herrEq⟩
                      · refine ⟨?_, ?_⟩
                        · rw [hstack2, hstackAppend]
                          simp
                        · intro o
                          have hnil : ([] : List ObjId).occurs o = 0 := rfl
                          rw [hocc2, hoccAll o, List.occurs_cons obj pushed2 o,
                            List.occurs_cons obj [] o, hnil]
                          omega
                  | refused cur st2 m2 ref2 =>
                      simp only [hres] at hrec
                      obtain ⟨hcur, hcore2, href2, ⟨pushed2, hpushed2⟩⟩ := hrec
                      dsimp only
                      obtain ⟨hstack2, hocc2⟩ := hpushed2
                      refine ⟨hcur, ?_, href2, ⟨obj :: pushed2, ?_⟩⟩
                      · exact ⟨hcore2.1, hcore2.2.1, hcore2.2.2.1,
                          hcore2.2.2.2.1.trans hframes',
                          hcore2.2.2.2.2.1.trans (hrootImp hne),
                          hcore2.2.2.2.2.2.1.trans hkcEq,
                          hcore2.2.2.2.2.2.2.trans herrEq⟩
                      · refine ⟨?_, ?_⟩
                        · rw [hstack2, hstackAppend]
                          simp
                        · intro o
                          have hnil : ([] : List ObjId).occurs o = 0 := rfl
                          rw [hocc2, hoccAll o, List.occurs_cons obj pushed2 o,
                            List.occurs_cons obj [] o, hnil]
                          omega
                  | noMemory cur st2 m2 ref2 =>
                      simp only [hres] at hrec
                      obtain ⟨hcur, href2, hcore2, ⟨pushed2, hpushed2⟩⟩ := hrec
                      dsimp only
                      obtain ⟨hstack2, hocc2⟩ := hpushed2
                      refine ⟨hcur, href2, ?_, ⟨obj :: pushed2, ?_⟩⟩
                      · exact ⟨hcore2.1, hcore2.2.1, hcore2.2.2.1,
                          hcore2.2.2.2.1.trans hframes',
                          hcore2.2.2.2.2.1.trans (hrootImp hne),
                          hcore2.2.2.2.2.2.1.trans hkcEq,
                          hcore2.2.2.2.2.2.2.trans herrEq⟩
                      · refine ⟨?_, ?_⟩
                        · rw [hstack2, hstackAppend]
                          simp
                        · intro o
                          have hnil : ([] : List ObjId).occurs o = 0 := rfl
                          rw [hocc2, hoccAll o, List.occurs_cons obj pushed2 o,
                            List.occurs_cons obj [] o, hnil]
                          omega

private theorem list_occurs_append_local (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

private theorem RunPushed_trans {st st' st'' : FusedDomState}
    {p q : List ObjId}
    (h1 : RunPushed st st' p) (h2 : RunPushed st' st'' q) :
    RunPushed st st'' (p ++ q) := by
  obtain ⟨hstack1, hocc1⟩ := h1
  obtain ⟨hstack2, hocc2⟩ := h2
  refine ⟨?_, ?_⟩
  · rw [hstack2, hstack1, List.map_append, List.append_assoc]
  · intro o
    rw [hocc2 o, hocc1 o, list_occurs_append_local]
    omega

private theorem parseLiteralRunAux_trace {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) (bs : Bytes) (objTrue objFalse objNull : ObjId)
    (orig : Nat) (refusal0 : ParserRefusal) :
    ∀ (fuel i : Nat) (st : FusedDomState) (m : Mem) (acc : List ObjId),
      bs.size - i + 1 ≤ fuel →
      i < bs.size →
      FusedDomInv S m st →
      st.base.frames ≠ [] →
      CachedLiteralsLive st objTrue objFalse objNull →
      match parseLiteralRunAux A bs objTrue objFalse objNull orig fuel i st m
          refusal0 with
      | .outOfFuel _ _ _ _ =>
          literalRunTraceAux bs objTrue objFalse objNull fuel i acc = .outOfFuel
      | .refused cur st' m' ref' =>
          ∃ off pushed,
            cur = orig ∧ ref' = badLiteralRefusal off ∧
            literalRunTraceAux bs objTrue objFalse objNull fuel i acc =
              .refused off (acc ++ pushed) ∧
            RunPushed st st' pushed
      | .ok cur st' m' ref' =>
          ∃ pushed,
            literalRunTraceAux bs objTrue objFalse objNull fuel i acc =
              .ok cur (acc ++ pushed) ∧
            RunPushed st st' pushed
      | .noMemory cur st' m' ref' =>
          cur = orig ∧ ref' = refusal0 ∧
          ∃ pushed rest tRes,
            RunPushed st st' pushed ∧
            literalRunTraceAux bs objTrue objFalse objNull fuel i acc = tRes ∧
            tRes.pushed? = some (acc ++ pushed ++ rest) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i st m acc hfuel hi hst hne hlive
      omega
  | succ fuel ih =>
      intro i st m acc hfuel hi hst hne hlive
      simp only [parseLiteralRunAux]
      cases hlit : literalAtSource bs i objTrue objFalse objNull with
      | badLiteral off =>
          dsimp only
          refine ⟨off, [], rfl, rfl, ?_, ?_⟩
          · simp only [literalRunTraceAux, hlit]
            simp
          · simp [RunPushed, List.occurs]
      | ok after obj =>
          obtain ⟨hobjs, hafterLens, hiSize, hafterLe⟩ :=
            literalAtSource_ok_facts hlit
          have hliveObj : st.base.refs.inv.heap.live obj = true := by
            rcases hobjs with rfl | rfl | rfl
            · exact hlive.1
            · exact hlive.2.1
            · exact hlive.2.2
          have hpushDen : literalRunPush A m st obj =
              FusedPushCachedDenotes A m st obj :=
            literalRunPush_eq_pushCached hne hst.valid.2.1
          dsimp only
          rw [hpushDen]
          cases hpush : FusedPushCachedDenotes A m st obj with
          | error e st' m' =>
              obtain ⟨he, hmEq, hstEq⟩ :=
                pushCached_error_summary hA hst obj hliveObj hpush
              dsimp only
              refine ⟨rfl, rfl, ?_⟩
              let tRes := literalRunTraceAux bs objTrue objFalse objNull
                (fuel + 1) i acc
              have hstep : tRes =
                  (match literalRunNext bs after with
                   | .cont k => literalRunTraceAux bs objTrue objFalse objNull
                       fuel k (acc ++ [obj])
                   | .stop cursor => .ok cursor (acc ++ [obj])) := by
                simp [tRes, literalRunTraceAux, hlit]
              cases hnext : literalRunNext bs after with
              | stop cur =>
                  refine ⟨[], [obj], tRes, ?_, rfl, ?_⟩
                  · simp [RunPushed, hstEq, List.occurs]
                  · rw [hstep]
                    simp [hnext, LiteralRunTrace.pushed?]
              | cont k =>
                  have ⟨hafterK, hkSize⟩ := literalRunNext_cont_facts hnext
                  have hiAfter : i < after := by
                    rcases hafterLens with h | h <;> rw [h] <;> omega
                  have hfuel' : bs.size - k + 1 ≤ fuel := by omega
                  have hnot := literalRunTraceAux_notOutOfFuel bs objTrue
                    objFalse objNull fuel k (acc ++ [obj]) hfuel' hkSize
                  cases ht : literalRunTraceAux bs objTrue objFalse objNull
                      fuel k (acc ++ [obj]) with
                  | outOfFuel =>
                      exact absurd ht hnot
                  | ok cur pushedTail =>
                      have hpre := literalRunTraceAux_prefix bs objTrue
                        objFalse objNull fuel k (acc ++ [obj])
                        (LiteralRunTrace.ok cur pushedTail) ht
                      obtain ⟨suffix, hsuffix⟩ := hpre
                      refine ⟨[], [obj] ++ suffix, tRes, ?_, ?_, ?_⟩
                      · simp [RunPushed, hstEq, List.occurs]
                      · rw [hstep]
                        simp only [literalRunTraceAux, hlit, hnext, ht]
                      · simp only [hstep, hnext, ht, LiteralRunTrace.pushed?, hsuffix]
                        simp [List.append_assoc]
                  | refused offTail pushedTail =>
                      have hpre := literalRunTraceAux_prefix bs objTrue
                        objFalse objNull fuel k (acc ++ [obj])
                        (LiteralRunTrace.refused offTail pushedTail) ht
                      obtain ⟨suffix, hsuffix⟩ := hpre
                      refine ⟨[], [obj] ++ suffix, tRes, ?_, ?_, ?_⟩
                      · simp [RunPushed, hstEq, List.occurs]
                      · rw [hstep]
                        simp only [literalRunTraceAux, hlit, hnext, ht]
                      · simp only [hstep, hnext, ht, LiteralRunTrace.pushed?, hsuffix]
                        simp [List.append_assoc]
          | ok st' m' =>
              obtain ⟨hwf', hinv', hmulti', hinvEq, hframes',
                hstackCase, hoccObj, hoccOther, _, _, _⟩ :=
                pushCached_ok_summary hA hst obj hliveObj hpush
              have hlive' := pushCached_live_cached hA hst obj hliveObj hpush hlive
              have hstackAppend : st'.base.refs.stack =
                  st.base.refs.stack ++ [some obj] := by
                rcases hstackCase with ⟨hfEmpty, _⟩ | ⟨-, hstack⟩
                · exact absurd hfEmpty hne
                · exact hstack
              have hoccAll : ∀ o, st'.base.refs.inv.owned.occurs o =
                  st.base.refs.inv.owned.occurs o + ([obj] : List ObjId).occurs o := by
                intro o
                by_cases ho : o = obj
                · rw [ho]
                  have hone : ([obj] : List ObjId).occurs obj = 1 := by
                    rw [List.occurs_cons]; simp [List.occurs]
                  rw [hoccObj, hone]
                · have hbo : obj ≠ o := fun h => ho h.symm
                  have hsingle : ([obj] : List ObjId).occurs o = (if obj = o then 1 else 0) := by
                    rw [List.occurs_cons]; simp [List.occurs]
                  have hzero : ([obj] : List ObjId).occurs o = 0 := by
                    rw [hsingle]; simp [hbo]
                  rw [hzero, Nat.add_zero]
                  exact hoccOther o ho
              have hpushed1 : RunPushed st st' [obj] :=
                ⟨hstackAppend, hoccAll⟩
              dsimp only
              cases hnext : literalRunNext bs after with
              | stop cur =>
                  dsimp only
                  refine ⟨[obj], ?_, hpushed1⟩
                  simp only [literalRunTraceAux, hlit, hnext]
              | cont k =>
                  have ⟨hafterK, hkSize⟩ := literalRunNext_cont_facts hnext
                  have hiAfter : i < after := by
                    rcases hafterLens with h | h <;> rw [h] <;> omega
                  have hfuel' : bs.size - k + 1 ≤ fuel := by omega
                  have hne' : st'.base.frames ≠ [] := by
                    rw [hframes']; exact hne
                  have hrec := ih k st' m' (acc ++ [obj]) hfuel' hkSize hinv' hne' hlive'
                  dsimp only
                  cases hres : parseLiteralRunAux A bs objTrue objFalse objNull
                      orig fuel k st' m' refusal0 with
                  | outOfFuel _ _ _ _ =>
                      simp only [hres] at hrec
                      simp only [literalRunTraceAux, hlit, hnext, hres]
                      exact hrec
                  | ok cur st2 m2 ref2 =>
                      simp only [hres] at hrec
                      obtain ⟨pushed2, htrace2, hpushed2⟩ := hrec
                      dsimp only
                      refine ⟨[obj] ++ pushed2, ?_, RunPushed_trans hpushed1 hpushed2⟩
                      rw [show literalRunTraceAux bs objTrue objFalse objNull
                          (fuel + 1) i acc =
                          literalRunTraceAux bs objTrue objFalse objNull
                            fuel k (acc ++ [obj]) by
                        simp only [literalRunTraceAux, hlit, hnext]]
                      rw [htrace2, List.append_assoc]
                  | refused cur st2 m2 ref2 =>
                      simp only [hres] at hrec
                      obtain ⟨off, pushed2, hcur, href, htrace2, hpushed2⟩ := hrec
                      dsimp only
                      refine ⟨off, [obj] ++ pushed2, hcur, href, ?_,
                        RunPushed_trans hpushed1 hpushed2⟩
                      rw [show literalRunTraceAux bs objTrue objFalse objNull
                          (fuel + 1) i acc =
                          literalRunTraceAux bs objTrue objFalse objNull
                            fuel k (acc ++ [obj]) by
                        simp only [literalRunTraceAux, hlit, hnext]]
                      rw [htrace2, List.append_assoc]
                  | noMemory cur st2 m2 ref2 =>
                      simp only [hres] at hrec
                      obtain ⟨hcur, href, pushed2, rest, tRes2, hpushed2,
                        htrace2, hpushedTrace2⟩ := hrec
                      dsimp only
                      refine ⟨hcur, href, [obj] ++ pushed2, rest, tRes2,
                        RunPushed_trans hpushed1 hpushed2, ?_, ?_⟩
                      · rw [show literalRunTraceAux bs objTrue objFalse objNull
                            (fuel + 1) i acc =
                            literalRunTraceAux bs objTrue objFalse objNull
                              fuel k (acc ++ [obj]) by
                          simp only [literalRunTraceAux, hlit, hnext]]
                        exact htrace2
                      · rw [hpushedTrace2, List.append_assoc]
                        simp [List.append_assoc]

/-- `Parser.parseLiteralRun` source contract.  A successful run updates the
cursor to the stop position recorded by the literal/separator dispatch (the
comma position when the run stops before a comma whose successor is not a
literal), leaves the refusal record unchanged, and publishes the pushed
literals with one owned occurrence each while preserving memory and builder
invariants.  A literal refusal or reservation failure keeps `self.i` at the
entry cursor, publishes the values already stored through `errdefer`, and
preserves the builder/memory invariants; the refusal additionally writes
reason 3 at the failing offset. -/
theorem parseLiteralRunSource_contract {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (hne : st.base.frames ≠ [])
    (bs : Bytes) (start : Nat) (refusal : ParserRefusal)
    (objTrue objFalse objNull : ObjId)
    (hStart : start < bs.size)
    (hlive : CachedLiteralsLive st objTrue objFalse objNull) :
    match parseLiteralRunSource A bs start st m refusal
        objTrue objFalse objNull with
    | .outOfFuel _ _ _ _ => False
    | .refused cur st' m' ref' =>
        cur = start ∧ RunCore S st m st' m' ∧
        (∃ off, ref' = badLiteralRefusal off) ∧
        ∃ pushed, RunPushed st st' pushed
    | .ok cur st' m' ref' =>
        cur ≤ bs.size ∧ ref' = refusal ∧ RunCore S st m st' m' ∧
        ∃ pushed, RunPushed st st' pushed
    | .noMemory cur st' m' ref' =>
        cur = start ∧ ref' = refusal ∧ RunCore S st m st' m' ∧
        ∃ pushed, RunPushed st st' pushed := by
  unfold parseLiteralRunSource
  exact parseLiteralRunAux_contract hA bs objTrue objFalse objNull start refusal
    (bs.size + 1) start st m (by omega) hStart hst hne hlive

/-- The exact literal/separator characteristic of `Parser.parseLiteralRun`:
the pure trace over `literalAtSource` and `literalRunNext` pins the successful
stop cursor and its pushed literal list, the failing literal offset and its
already-pushed prefix on a literal refusal, and the pushed prefix together with
the remaining trace suffix on a reservation failure. -/
theorem parseLiteralRunSource_characteristic {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (hne : st.base.frames ≠ [])
    (bs : Bytes) (start : Nat) (refusal : ParserRefusal)
    (objTrue objFalse objNull : ObjId)
    (hStart : start < bs.size)
    (hlive : CachedLiteralsLive st objTrue objFalse objNull) :
    match parseLiteralRunSource A bs start st m refusal
        objTrue objFalse objNull with
    | .outOfFuel _ _ _ _ =>
        literalRunTraceAux bs objTrue objFalse objNull (bs.size + 1) start [] =
          .outOfFuel
    | .refused cur st' m' ref' =>
        ∃ off pushed,
          cur = start ∧ ref' = badLiteralRefusal off ∧
          literalRunTraceAux bs objTrue objFalse objNull (bs.size + 1) start [] =
            .refused off pushed ∧
          RunPushed st st' pushed
    | .ok cur st' m' ref' =>
        ∃ pushed,
          literalRunTraceAux bs objTrue objFalse objNull (bs.size + 1) start [] =
            .ok cur pushed ∧
          RunPushed st st' pushed
    | .noMemory cur st' m' ref' =>
        cur = start ∧ ref' = refusal ∧
        ∃ pushed rest tRes,
          RunPushed st st' pushed ∧
          literalRunTraceAux bs objTrue objFalse objNull (bs.size + 1) start [] =
            tRes ∧
          tRes.pushed? = some (pushed ++ rest) := by
  unfold parseLiteralRunSource
  have h := parseLiteralRunAux_trace (S := S) (A := A) hA bs objTrue
    objFalse objNull start refusal (bs.size + 1) start st m [] (by omega)
    hStart hst hne hlive
  simpa [List.append_nil] using h

/-! ## Non-vacuity witnesses -/

private def parseSampleFrame : FusedFrame :=
  { isObject := false, start := 0, failed := false }

private def parseSampleFullNoneStack : List (Option ObjId) :=
  List.replicate fusedInlineNodes none

private theorem parse_replicate_none_filterMap (n : Nat) :
    (List.replicate n (none : Option ObjId)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem parseFullNoneStack_length :
    parseSampleFullNoneStack.length = fusedInlineNodes := by
  simp [parseSampleFullNoneStack]

private theorem parseFullNoneStack_filterMap :
    parseSampleFullNoneStack.filterMap id = [] := by
  simp [parseSampleFullNoneStack, parse_replicate_none_filterMap]

private theorem parseSampleMultiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private def parseSampleInlineState (stack : List (Option ObjId)) (cap : Nat)
    (frames : List FusedFrame) : FusedDomState :=
  { base :=
      { refs := { inv := sampleInvocation, cache := [], stack := stack, root := none }
        stackCap := cap
        onHeap := false
        frames := frames
        pending := none
        scratch := ScratchState.empty
        keyCache := none
        cacheEnabled := true }
    stackPtr := none
    cachePtr := none
    cacheElemSize := 0 }

private def parseNoAlloc : AllocOp :=
  { alloc := fun _ _ => none }

private theorem parseNoAlloc_admissible : parseNoAlloc.Admissible := by
  intro m n p m' hwf h
  simp [parseNoAlloc] at h

private theorem parseSampleInlineValid_of (stack : List (Option ObjId))
    (cap : Nat) (frames : List FusedFrame)
    (hbound : ∀ o, (stack.filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o)
    (hlen : stack.length ≤ cap) (hcap : cap ≤ maxUsize)
    (hflen : frames.length ≤ maxFrames)
    (hstart : ∀ f ∈ frames, f.start ≤ stack.length) :
    FusedBuilderValid sampleSingletons Mem.empty
      (parseSampleInlineState stack cap frames).base := by
  refine ⟨⟨parseSampleMultiSafe, ?_⟩, hlen, hcap, hflen, hstart, ?_, ?_⟩
  · intro o
    have hb := hbound o
    have hz : ([] : List ObjId).occurs o = 0 := rfl
    have hroot : rootOccurs none o = 0 := by simp [rootOccurs, List.occurs]
    simp only [parseSampleInlineState, FusedRefs.OwnedBound,
      FusedRefs.stackIds, hz, hroot, Nat.zero_add, Nat.add_zero]
    exact hb
  · simp [parseSampleInlineState, ScratchState.WF, ScratchState.empty]
  · intro kc hkc
    simp [parseSampleInlineState] at hkc

private theorem parseSampleInlineInv (stack : List (Option ObjId))
    (cap : Nat) (frames : List FusedFrame)
    (hbound : ∀ o, (stack.filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o)
    (hlen : stack.length ≤ cap) (hcap : cap ≤ maxUsize)
    (hflen : frames.length ≤ maxFrames)
    (hstart : ∀ f ∈ frames, f.start ≤ stack.length)
    (hord : (frames.map FusedFrame.start).Pairwise (· ≤ ·))
    (hcapShape : cap = 0 ∨ cap = fusedInlineNodes) :
    FusedDomInv sampleSingletons Mem.empty
      (parseSampleInlineState stack cap frames) := by
  refine ⟨Mem.empty_WF,
    parseSampleInlineValid_of stack cap frames hbound hlen hcap hflen hstart,
    hord, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hon
    simp [parseSampleInlineState] at hon
  · intro honF
    exact ⟨rfl, hcapShape⟩
  · refine ⟨?_, ?_⟩
    · simp [parseSampleInlineState]
    · intro kc hkc
      simp [parseSampleInlineState] at hkc
  · rfl
  · intro o
    have hb := (parseSampleInlineValid_of stack cap frames hbound hlen hcap
      hflen hstart).1.2 o
    have htr : (parseSampleInlineState stack cap frames).trackedOccurs o =
        (stack.filterMap id).occurs o := by
      rw [FusedDomState.trackedOccurs, FusedDomState.trackedIds]
      simp [parseSampleInlineState, FusedRefs.stackIds, rootOccurs,
        List.occurs]
    rw [htr]
    unfold FusedRefs.OwnedBound at hb
    simpa [parseSampleInlineState, FusedRefs.stackIds, rootOccurs,
      List.occurs] using hb
  · intro sp cp hsp
    simp [parseSampleInlineState] at hsp
  · intro sp q hsp
    simp [parseSampleInlineState] at hsp
  · intro cp q hcp
    simp [parseSampleInlineState] at hcp

private theorem parse_bound_empty (o : ObjId) :
    (([] : List (Option ObjId)).filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o := by
  change ([] : List ObjId).occurs o ≤ sampleInvocation.owned.occurs o
  rw [show ([].occurs o) = 0 from rfl]
  exact Nat.zero_le _

private theorem parse_bound_full (o : ObjId) :
    (parseSampleFullNoneStack.filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o := by
  rw [parseFullNoneStack_filterMap]
  change ([] : List ObjId).occurs o ≤ sampleInvocation.owned.occurs o
  rw [show ([].occurs o) = 0 from rfl]
  exact Nat.zero_le _

@[reducible] private def parseRootState : FusedDomState :=
  parseSampleInlineState [] fusedInlineNodes []

@[reducible] private def parseFrameState : FusedDomState :=
  parseSampleInlineState [] 0 [parseSampleFrame]

@[reducible] private def parseFullFrameState : FusedDomState :=
  parseSampleInlineState parseSampleFullNoneStack fusedInlineNodes [parseSampleFrame]

private theorem parseRootInv : FusedDomInv sampleSingletons Mem.empty parseRootState := by
  apply parseSampleInlineInv
  · exact parse_bound_empty
  · decide
  · decide
  · decide
  · intro f hf; cases hf
  · simp [List.Pairwise]
  · exact Or.inr rfl

private theorem parseFrameInv : FusedDomInv sampleSingletons Mem.empty parseFrameState := by
  apply parseSampleInlineInv
  · exact parse_bound_empty
  · decide
  · decide
  · decide
  · intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    simp [parseSampleFrame]
  · simp
  · exact Or.inl rfl

private theorem parseFullFrameInv :
    FusedDomInv sampleSingletons Mem.empty parseFullFrameState := by
  apply parseSampleInlineInv
  · exact parse_bound_full
  · simp [parseFullFrameState, parseSampleInlineState,
      parseSampleFullNoneStack, fusedInlineNodes]
  · decide
  · decide
  · intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    simp [parseSampleFrame]
  · simp
  · exact Or.inr rfl

private theorem parse_sample_live0 : sampleInvocation.heap.live 0 = true := by decide
private theorem parse_sample_live1 : sampleInvocation.heap.live 1 = true := by decide
private theorem parse_sample_live2 : sampleInvocation.heap.live 2 = true := by decide

private theorem parseRootCachedLive : CachedLiteralsLive parseRootState 1 2 0 :=
  ⟨parse_sample_live1, parse_sample_live2, parse_sample_live0⟩

private theorem parseFrameCachedLive : CachedLiteralsLive parseFrameState 1 2 0 :=
  ⟨parse_sample_live1, parse_sample_live2, parse_sample_live0⟩

private theorem parseFullFrameCachedLive :
    CachedLiteralsLive parseFullFrameState 1 2 0 :=
  ⟨parse_sample_live1, parse_sample_live2, parse_sample_live0⟩

private def parseEmptyRefusal : ParserRefusal := ⟨0, 0, false⟩


/-! ## Witnessed source outcomes -/

private theorem parseRootFramesEmpty :
    parseRootState.base.frames = [] := by
  simp [parseRootState, parseSampleInlineState]

/-- A successful `true` literal at depth zero writes the root singleton and
does not touch the stack or memory. -/
theorem witness_parseLiteral_root :
    parseLiteralSource m1Alloc
        (ByteString.literal [0x74, 0x72, 0x75, 0x65, 0x20])
        0 parseRootState Mem.empty parseEmptyRefusal 1 2 0 =
      .ok 4 (retainRootState parseRootState 1) Mem.empty parseEmptyRefusal ∧
      (retainRootState parseRootState 1).base.refs.root = some 1 ∧
      (retainRootState parseRootState 1).base.refs.stack = [] ∧
      (retainRootState parseRootState 1).base.refs.inv.owned.occurs 1 =
        parseRootState.base.refs.inv.owned.occurs 1 + 1 := by
  have hlit : literalAtSource (ByteString.literal [0x74, 0x72, 0x75, 0x65, 0x20])
      0 1 2 0 = .ok 4 1 := by decide
  have hroot := (Fused_pushCached_contract (S := sampleSingletons) (A := m1Alloc)
    m1Alloc_admissible parseRootInv 1 parse_sample_live1).1 parseRootFramesEmpty
  obtain ⟨hpush, hinv, hmulti, hrootVal, hstack, hframes, hoccObj, hoccGen⟩ := hroot
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [parseLiteralSource, hlit, hpush]
  · exact hrootVal
  · exact hstack
  · exact hoccObj

/-- A bad literal byte writes reason 3 at the failing offset, leaves the
cursor at the entry position, and makes no sink or memory change. -/
theorem witness_parseLiteral_bad :
    parseLiteralSource m1Alloc
        (ByteString.literal [0x74, 0x72, 0x78, 0x65, 0x20])
        0 parseRootState Mem.empty parseEmptyRefusal 1 2 0 =
      .refused 0 parseRootState Mem.empty ⟨3, 2, false⟩ := by
  have hlit : literalAtSource (ByteString.literal [0x74, 0x72, 0x78, 0x65, 0x20])
      0 1 2 0 = .badLiteral 2 := by decide
  simp [parseLiteralSource, hlit, badLiteralRefusal, parseEmptyRefusal]

private theorem parseFullFrameFramesNe :
    parseFullFrameState.base.frames ≠ [] := by
  simp [parseFullFrameState, parseSampleInlineState]

private theorem parseFullFrameStackFull :
    parseFullFrameState.base.refs.stack.length =
      parseFullFrameState.base.stackCap := by
  simp [parseFullFrameState, parseSampleInlineState, parseSampleFullNoneStack,
    fusedInlineNodes]

private theorem parseFullFrameNeed65 :
    parseFullFrameState.base.refs.stack.length + 1 = 65 := by
  simp [parseFullFrameState, parseSampleInlineState, parseSampleFullNoneStack,
    fusedInlineNodes]

private theorem parseFullFrameEnsureFail :
    FusedEnsureDenotes parseNoAlloc Mem.empty parseFullFrameState
        (parseFullFrameState.base.refs.stack.length + 1) =
      .fail Mem.empty := by
  rw [parseFullFrameNeed65]
  unfold FusedEnsureDenotes
  have hnotfit : ¬ (65 : Nat) ≤ parseFullFrameState.base.stackCap := by
    simp [parseFullFrameState, parseSampleInlineState, fusedInlineNodes]
  have hnotinline : ¬ (parseFullFrameState.base.onHeap = false ∧
      (65 : Nat) ≤ fusedInlineNodes) := by
    simp [parseFullFrameState, parseSampleInlineState, fusedInlineNodes]
  rw [if_neg hnotfit, if_neg hnotinline]
  dsimp only
  have hstart : fusedEnsureStartCap parseFullFrameState = 64 := by
    simp [parseFullFrameState, parseSampleInlineState, fusedEnsureStartCap,
      fusedInlineNodes]
  rw [hstart]
  have hcap : fusedGrowCap 64 65 = some 256 := by decide
  rw [hcap]
  dsimp only
  unfold sliceAlloc
  rw [if_neg (by decide : (256 : Nat) ≠ 0)]
  rw [if_neg (by decide : ¬ (fusedStackElemSize = 0 ∨
    maxUsize / fusedStackElemSize < 256))]
  simp [parseNoAlloc]

private theorem parseFullFramePushCachedFail :
    FusedPushCachedDenotes parseNoAlloc Mem.empty parseFullFrameState 1 =
      .error .noMemory parseFullFrameState Mem.empty := by
  unfold FusedPushCachedDenotes
  rw [if_neg parseFullFrameFramesNe]
  have hnotlt : ¬ parseFullFrameState.base.refs.stack.length <
      parseFullFrameState.base.stackCap := by
    have := parseFullFrameStackFull
    omega
  rw [if_neg hnotlt]
  rw [parseFullFrameEnsureFail]

private theorem parseFullFrameLiteralRunPushFail :
    literalRunPush parseNoAlloc Mem.empty parseFullFrameState 1 =
      .error .noMemory parseFullFrameState Mem.empty := by
  unfold literalRunPush
  rw [if_pos parseFullFrameStackFull]
  unfold FusedReserveDenotes
  rw [parseFullFrameEnsureFail]

/-- A full inline stack under a frame makes `pushCached` refuse with
`NoMemory`; `self.i` has already advanced to the literal's end and the sink
and memory are unchanged. -/
theorem witness_parseLiteral_push_noMemory :
    parseLiteralSource parseNoAlloc
        (ByteString.literal [0x74, 0x72, 0x75, 0x65, 0x20])
        0 parseFullFrameState Mem.empty parseEmptyRefusal 1 2 0 =
      .noMemory 4 parseFullFrameState Mem.empty parseEmptyRefusal := by
  have hlit : literalAtSource (ByteString.literal [0x74, 0x72, 0x75, 0x65, 0x20])
      0 1 2 0 = .ok 4 1 := by decide
  simp [parseLiteralSource, hlit, parseFullFramePushCachedFail]

private theorem parseFrameStackEmpty :
    parseFrameState.base.refs.stack = [] := by
  simp [parseFrameState, parseSampleInlineState]

private theorem parseFrameCapZero :
    parseFrameState.base.stackCap = 0 := by
  simp [parseFrameState, parseSampleInlineState]

private theorem parseFrameFramesNe :
    parseFrameState.base.frames ≠ [] := by
  simp [parseFrameState, parseSampleInlineState]

private theorem parseFrameReserveInline :
    FusedReserveDenotes m1Alloc Mem.empty parseFrameState 1 =
      .ok (ensureInlineState parseFrameState) Mem.empty := by
  unfold FusedReserveDenotes FusedEnsureDenotes
  have hnotfit : ¬ (1 : Nat) ≤ parseFrameState.base.stackCap := by
    rw [parseFrameCapZero]; decide
  have hinl : parseFrameState.base.onHeap = false ∧
      (1 : Nat) ≤ fusedInlineNodes := by
    simp [parseFrameState, parseSampleInlineState, fusedInlineNodes]
  rw [if_neg hnotfit, if_pos hinl]

private theorem parseFramePush1 :
    literalRunPush m1Alloc Mem.empty parseFrameState 1 =
      .ok (retainPushStackState (ensureInlineState parseFrameState) 1)
        Mem.empty := by
  unfold literalRunPush
  have hfull : parseFrameState.base.refs.stack.length =
      parseFrameState.base.stackCap := by
    simp [parseFrameState, parseSampleInlineState]
  have hlen : parseFrameState.base.refs.stack.length + 1 = 1 := by
    rw [parseFrameStackEmpty]; rfl
  rw [if_pos hfull, hlen, parseFrameReserveInline]
  simp [ensureInlineState, retainPushStackState, writeStackSlotMem,
    parseFrameState, parseSampleInlineState]

private theorem parseFramePush2 :
    let st1 := retainPushStackState (ensureInlineState parseFrameState) 1
    literalRunPush m1Alloc Mem.empty st1 2 =
      .ok (retainPushStackState st1 2) Mem.empty := by
  dsimp only
  unfold literalRunPush
  have hne : (retainPushStackState (ensureInlineState parseFrameState) 1).base.refs.stack.length ≠
      (retainPushStackState (ensureInlineState parseFrameState) 1).base.stackCap := by
    simp [retainPushStackState, ensureInlineState, parseFrameState,
      parseSampleInlineState, parseFrameStackEmpty, parseFrameCapZero,
      fusedInlineNodes]
  rw [if_neg hne]
  simp [retainPushStackState, ensureInlineState, writeStackSlotMem,
    parseFrameState, parseSampleInlineState, parseFrameStackEmpty]

private def parseRunTwoDoc : Bytes :=
  ByteString.literal [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x20,
    0x66, 0x61, 0x6C, 0x73, 0x65, 0x5D]

private def parseRunRefuseDoc : Bytes :=
  ByteString.literal [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x20,
    0x74, 0x72, 0x75, 0x58, 0x5D]

private def parseRunOneDoc : Bytes :=
  ByteString.literal [0x5B, 0x74, 0x72, 0x75, 0x65, 0x5D]

private theorem parseRunTwo_lit1 :
    literalAtSource parseRunTwoDoc 1 1 2 0 = .ok 5 1 := by
  unfold parseRunTwoDoc; decide

private theorem parseRunTwo_next1 :
    literalRunNext parseRunTwoDoc 5 = .cont 7 := by
  unfold parseRunTwoDoc; decide

private theorem parseRunTwo_lit2 :
    literalAtSource parseRunTwoDoc 7 1 2 0 = .ok 12 2 := by
  unfold parseRunTwoDoc; decide

private theorem parseRunTwo_next2 :
    literalRunNext parseRunTwoDoc 12 = .stop 12 := by
  unfold parseRunTwoDoc; decide

private theorem parseFrameRetainedOccurs1 :
    ((sampleInvocation.retainCachedModel 1).retainCachedModel 2).owned.occurs 1 =
      sampleInvocation.owned.occurs 1 + 1 := by decide

private theorem parseFrameRetainedOccurs2 :
    ((sampleInvocation.retainCachedModel 1).retainCachedModel 2).owned.occurs 2 =
      sampleInvocation.owned.occurs 2 + 1 := by decide

/-- A two-literal run with a comma and whitespace appends both cached
singletons to the active stack, adds one owned occurrence for each, advances the
cursor to the closing bracket, and keeps refusal unchanged. -/
theorem witness_parseLiteralRun_two :
    parseLiteralRunSource m1Alloc parseRunTwoDoc 1 parseFrameState Mem.empty
        parseEmptyRefusal 1 2 0 =
      .ok 12
        (retainPushStackState
          (retainPushStackState (ensureInlineState parseFrameState) 1) 2)
        Mem.empty parseEmptyRefusal ∧
    (retainPushStackState
        (retainPushStackState (ensureInlineState parseFrameState) 1) 2).base.refs.stack =
      [some 1, some 2] ∧
    (retainPushStackState
        (retainPushStackState (ensureInlineState parseFrameState) 1) 2).base.refs.inv.owned.occurs 1 =
      parseFrameState.base.refs.inv.owned.occurs 1 + 1 ∧
    (retainPushStackState
        (retainPushStackState (ensureInlineState parseFrameState) 1) 2).base.refs.inv.owned.occurs 2 =
      parseFrameState.base.refs.inv.owned.occurs 2 + 1 := by
  have hmodel : parseLiteralRunSource m1Alloc parseRunTwoDoc 1 parseFrameState
      Mem.empty parseEmptyRefusal 1 2 0 =
      .ok 12
        (retainPushStackState
          (retainPushStackState (ensureInlineState parseFrameState) 1) 2)
        Mem.empty parseEmptyRefusal := by
    have hsize : parseRunTwoDoc.size = 13 := by decide
    unfold parseLiteralRunSource
    rw [hsize]
    simp only [parseLiteralRunAux, parseRunTwo_lit1, parseRunTwo_next1,
      parseRunTwo_lit2, parseRunTwo_next2, parseFramePush1, parseFramePush2]
  refine ⟨hmodel, ?_, ?_, ?_⟩
  · simp [retainPushStackState, ensureInlineState, parseFrameState,
      parseSampleInlineState]
  · simpa [retainPushStackState, ensureInlineState, parseFrameState,
      parseSampleInlineState] using parseFrameRetainedOccurs1
  · simpa [retainPushStackState, ensureInlineState, parseFrameState,
      parseSampleInlineState] using parseFrameRetainedOccurs2

private theorem parseRunRefuse_lit1 :
    literalAtSource parseRunRefuseDoc 1 1 2 0 = .ok 5 1 := by
  unfold parseRunRefuseDoc; decide

private theorem parseRunRefuse_next1 :
    literalRunNext parseRunRefuseDoc 5 = .cont 7 := by
  unfold parseRunRefuseDoc; decide

private theorem parseRunRefuse_lit2 :
    literalAtSource parseRunRefuseDoc 7 1 2 0 = .badLiteral 10 := by
  unfold parseRunRefuseDoc; decide

/-- A refusal on the second literal publishes the first pushed value through
`errdefer`, leaves `self.i` at the entry cursor, and writes reason 3 at the
failing offset. -/
theorem witness_parseLiteralRun_refusal :
    parseLiteralRunSource m1Alloc parseRunRefuseDoc 1 parseFrameState Mem.empty
        parseEmptyRefusal 1 2 0 =
      .refused 1
        (retainPushStackState (ensureInlineState parseFrameState) 1)
        Mem.empty (badLiteralRefusal 10) ∧
    (retainPushStackState (ensureInlineState parseFrameState) 1).base.refs.stack =
      [some 1] := by
  have hmodel : parseLiteralRunSource m1Alloc parseRunRefuseDoc 1 parseFrameState
      Mem.empty parseEmptyRefusal 1 2 0 =
      .refused 1
        (retainPushStackState (ensureInlineState parseFrameState) 1)
        Mem.empty (badLiteralRefusal 10) := by
    have hsize : parseRunRefuseDoc.size = 12 := by decide
    unfold parseLiteralRunSource
    rw [hsize]
    simp only [parseLiteralRunAux, parseRunRefuse_lit1,
      parseRunRefuse_next1, parseRunRefuse_lit2, parseFramePush1]
  exact ⟨hmodel, by simp [retainPushStackState, ensureInlineState,
    parseFrameState, parseSampleInlineState]⟩

private theorem parseRunOne_lit1 :
    literalAtSource parseRunOneDoc 1 1 2 0 = .ok 5 1 := by
  unfold parseRunOneDoc; decide

/-- A full inline stack makes the first `reserve(count + 1)` refuse with
`NoMemory`; the stack, memory, refusal and entry cursor are unchanged. -/
theorem witness_parseLiteralRun_noMemory :
    parseLiteralRunSource parseNoAlloc parseRunOneDoc 1 parseFullFrameState
        Mem.empty parseEmptyRefusal 1 2 0 =
      .noMemory 1 parseFullFrameState Mem.empty parseEmptyRefusal := by
  unfold parseLiteralRunSource
  simp only [parseLiteralRunAux, parseRunOne_lit1,
    parseFullFrameLiteralRunPushFail]

#print axioms witness_parseLiteral_root
#print axioms witness_parseLiteral_bad
#print axioms witness_parseLiteral_push_noMemory
#print axioms witness_parseLiteralRun_two
#print axioms witness_parseLiteralRun_refusal
#print axioms witness_parseLiteralRun_noMemory
#print axioms parseLiteralSource_contract
#print axioms parseLiteralRunSource_contract

end Zjson.Theory.ZigSubset.SourceClosure
