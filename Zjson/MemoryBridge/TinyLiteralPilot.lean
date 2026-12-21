/-
First exact source-pinned slice of the bounded direct builder
(`python/src/zigolean_tiny_ext.zig`): the `literal` leaf, the literal-only
restriction of `Tiny.run`/`Tiny.value` with trailing-junk release, and the
`materializeTiny` export wrapper.

The slice is the pilot for `TinyBuilderCore`: the source text and line range
are pinned, the source semantics is expressed in the core `TinyBuilderState`
and `TinyRunContract` vocabulary, the leaf constructors come from `TinyLeafOps`
(whose source equations are reconciled with the existing
`BuilderSourceContracts`, `RefcountLane`, and `ReleaseInline` contracts and
lifted into `TinyLeafPortfolio`), and the fallback/trailing-junk paths compose
`release` and `clearError`.  The `Tiny.run`/`Tiny.value` model here is the
literal-dispatch restriction of the source: other first bytes fall back in
the model where the source dispatches to `array`, `object`, `string` or
`number`; the full `Tiny.run` equivalence is deliberately not claimed.  The
exported `TinyMaterializeOps` operation is a concrete M1 operation with its
admissibility proved.

This module is the literal-only pilot composed into the complete tiny-builder
semantics in `BuilderSourceWalls/TinyRunClosure.lean`, where the remaining
tiny methods (`array`, `object`, `string`, `escapedString`, `number`), the
concrete `dom.newAsciiString` constructor realization, and the full
builder/key-cache integration and constructor portfolios supply the source
denotations closing the `zigolean_tiny_materialize` row with an empty
builder/input manifest and empty `builderInputWallZ0Features` census.  The
standalone key-cache begin entry guard, non-empty-frame store invariant, and
keyed ASCII lookup/retain/store branch are stated in `TinyCoreClient`
(conditional on the explicit `TinyAsciiStringClientSound` constructor
boundary).
-/
import Zjson.MemoryBridge.TinyBuilderCore

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.ModelFused

/-! ## Exact source pins -/

/-- Exact source text of `Tiny.literal` (`python/src/zigolean_tiny_ext.zig:390-412`). -/
def tinyLiteralSourceText : String :=
  "    fn literal(self: *Tiny) TinyError!*PyObject {\n" ++
  "        const d = self.doc;\n" ++
  "        const start = self.i;\n" ++
  "        const text: []const u8 = switch (d[@intCast(start)]) {\n" ++
  "            't' => \"true\",\n" ++
  "            'f' => \"false\",\n" ++
  "            else => \"null\",\n" ++
  "        };\n" ++
  "        if (start + text.len > self.n) return error.Fallback;\n" ++
  "        var k: usize = 0;\n" ++
  "        while (k < text.len) : (k += 1) {\n" ++
  "            if (d[@intCast(start + k)] != text[k]) return error.Fallback;\n" ++
  "        }\n" ++
  "        const after = start + text.len;\n" ++
  "        if (after < self.n and !isRunEnd(d[@intCast(after)]))\n" ++
  "            return error.Fallback;\n" ++
  "        self.i = after;\n" ++
  "        return switch (d[@intCast(start)]) {\n" ++
  "            't' => try dom.newTrue(),\n" ++
  "            'f' => try dom.newFalse(),\n" ++
  "            else => try dom.newNone(),\n" ++
  "        };\n" ++
  "    }"

/-- Exact source text of `Tiny.run` (`python/src/zigolean_tiny_ext.zig:115-124`). -/
def tinyRunSourceText : String :=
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

/-- Exact source text of `Tiny.value` (`python/src/zigolean_tiny_ext.zig:126-137`). -/
def tinyValueSourceText : String :=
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

/-- Exact source text of `materializeTiny` (`python/src/zigolean_tiny_ext.zig:527-537`). -/
def tinyMaterializeSourceText : String :=
  "fn materializeTiny(doc: [*]const u8, n: u64) callconv(.c) ?*PyObject {\n" ++
  "    // The exported entry owns its precondition: a wider offer from a future\n" ++
  "    // caller must not index past the fixed slot arrays.\n" ++
  "    if (n > tiny_bound) return null;\n" ++
  "    zigolean_keycache_begin(n);\n" ++
  "    var t = Tiny{ .doc = doc, .n = n };\n" ++
  "    return t.run() catch {\n" ++
  "        dom.clearError();\n" ++
  "        return null;\n" ++
  "    };\n" ++
  "}"

/-- Exact source text of the `Tiny` slot constants and error alias
(`python/src/zigolean_tiny_ext.zig:33,37,39`). -/
def tinyConstantsSourceText : String :=
  "const tiny_bound: u64 = dom.tiny_document_bytes;\n" ++
  "\n" ++
  "/// A flat run consumes at least two bytes per child (a byte and a comma), so\n" ++
  "/// this bound covers every frame a document of `tiny_bound` bytes can hold.\n" ++
  "const tiny_items = tiny_bound / 2 + 2;\n" ++
  "\n" ++
  "const TinyError = Fail || error{Fallback};"

/-- The pinned slice records: symbol, file, inclusive line range, exact text. -/
def tinyLiteralSlicePins : List (String × String × Nat × Nat × String) :=
  [ ("Tiny.literal", "python/src/zigolean_tiny_ext.zig", 390, 412,
      tinyLiteralSourceText)
  , ("Tiny.run", "python/src/zigolean_tiny_ext.zig", 115, 124,
      tinyRunSourceText)
  , ("Tiny.value", "python/src/zigolean_tiny_ext.zig", 126, 137,
      tinyValueSourceText)
  , ("materializeTiny", "python/src/zigolean_tiny_ext.zig", 527, 537,
      tinyMaterializeSourceText)
  , ("tiny constants", "python/src/zigolean_tiny_ext.zig", 33, 39,
      tinyConstantsSourceText) ]

private def tinyJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ tinyJoinLines xs

private def tinySliceText? (src : String) (startLine endLine : Nat) : Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (tinyJoinLines seg) else none

#eval do
  for entry in tinyLiteralSlicePins do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match tinySliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"Tiny pilot source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"Tiny pilot source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"Tiny pilot source slices: {tinyLiteralSlicePins.length} rows, all exact inclusive line texts match"

/-! ## The `Tiny` source-model helpers -/

/-- The source `isWs` predicate (`zigolean_tiny_ext.zig:49-51`). -/
def tinyIsWs (c : UInt8) : Bool :=
  c == 0x20 || c == 0x0A || c == 0x0D || c == 0x09

/-- `skipWs` loop model over the pure cursor bytes. -/
def tinySkipWsAux (bytes : Nat → UInt8) (n : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
      if i < n ∧ tinyIsWs (bytes i) = true then
        tinySkipWsAux bytes n fuel (i + 1)
      else i

/-- `Tiny.skipWs` at index `i0`. -/
def tinySkipWsModel (bytes : Nat → UInt8) (n i0 : Nat) : Nat :=
  tinySkipWsAux bytes n (n - i0 + 1) i0

theorem tinySkipWsAux_le (bytes : Nat → UInt8) (n : Nat) :
    ∀ fuel i, i ≤ n → tinySkipWsAux bytes n fuel i ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
      intro i hi
      simp [tinySkipWsAux]
      exact hi
  | succ fuel ih =>
      intro i hi
      by_cases h : i < n ∧ tinyIsWs (bytes i) = true
      · simp [tinySkipWsAux, h]
        exact ih (i + 1) (by omega)
      · simp [tinySkipWsAux, h]
        exact hi

theorem tinySkipWsModel_le (bytes : Nat → UInt8) (n i0 : Nat)
    (hi : i0 ≤ n) : tinySkipWsModel bytes n i0 ≤ n :=
  tinySkipWsAux_le bytes n (n - i0 + 1) i0 hi

/-- The state-level `Tiny.skipWs` transition. -/
def tinySkipWsStep (st : TinyBuilderState) : TinyBuilderState :=
  let i' := tinySkipWsModel st.cur.bytes st.cur.n st.cur.i
  { st with cur := { st.cur with i := i' } }

theorem tinySkipWsStep_invariant {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    TinyInvariant S m0 (tinySkipWsStep st) := by
  have hi : tinySkipWsModel st.cur.bytes st.cur.n st.cur.i ≤ st.cur.n :=
    tinySkipWsModel_le st.cur.bytes st.cur.n st.cur.i hinv.posLe
  exact hinv.cursorPos hi

/-- The literal token text selected by the first byte of the source switch. -/
def tinyLiteralTextFor (c : UInt8) : List UInt8 :=
  if c = 0x74 then [0x74, 0x72, 0x75, 0x65]
  else if c = 0x66 then [0x66, 0x61, 0x6C, 0x73, 0x65]
  else [0x6E, 0x75, 0x6C, 0x6C]

/-- The source scalar loop's byte comparison. -/
def tinyMatchBytesFrom (get : Nat → UInt8) (start : Nat) : List UInt8 → Bool
  | [] => true
  | b :: rest =>
      if get start = b then tinyMatchBytesFrom get (start + 1) rest else false

theorem tinyMatchBytesFrom_iff (get : Nat → UInt8) (start : Nat) :
    ∀ text : List UInt8,
      tinyMatchBytesFrom get start text = true ↔
        ∀ k, k < text.length → get (start + k) = text.getD k 0 := by
  intro text
  induction text generalizing start with
  | nil => simp [tinyMatchBytesFrom]
  | cons b rest ih =>
      by_cases hb : get start = b
      · rw [tinyMatchBytesFrom, if_pos hb]
        constructor
        · intro h k hk
          cases k with
          | zero =>
              simpa using hb
          | succ k =>
              have hk' : k < rest.length := by simpa using hk
              have hrec := (ih (start + 1)).mp h k hk'
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
        · intro h
          apply (ih (start + 1)).mpr
          intro k hk
          have hstep := h (k + 1) (by simp [hk])
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep
      · rw [tinyMatchBytesFrom, if_neg hb]
        constructor
        · intro hfalse
          cases hfalse
        · intro h
          have h0 : get start = b := by simpa using h 0 (by simp)
          exact False.elim (hb h0)

theorem tinyLiteralTextFor_nonempty (c : UInt8) :
    0 < (tinyLiteralTextFor c).length := by
  unfold tinyLiteralTextFor
  by_cases h1 : c = 0x74 <;> by_cases h2 : c = 0x66 <;> simp [h1, h2]

/-- The first byte of the literal at the cursor. -/
def tinyLiteralFirst (st : TinyBuilderState) : UInt8 :=
  st.cur.bytes st.cur.i

/-- The literal text selected by the first byte. -/
def tinyLiteralTextAt (st : TinyBuilderState) : List UInt8 :=
  tinyLiteralTextFor (tinyLiteralFirst st)

/-- The cursor position after the literal text. -/
def tinyLiteralAfter (st : TinyBuilderState) : Nat :=
  st.cur.i + (tinyLiteralTextAt st).length

/-- The `Tiny.literal` source model. -/
def tinyLiteralStep (S : Singletons) (ops : TinyLeafOps S)
    (st : TinyBuilderState) : TinyResult ObjId × TinyBuilderState :=
  if tinyLiteralAfter st > st.cur.n then (.error .fallback, st)
  else if !tinyMatchBytesFrom st.cur.bytes st.cur.i (tinyLiteralTextAt st) then
    (.error .fallback, st)
  else if decide (tinyLiteralAfter st < st.cur.n) &&
      !isRunEnd (st.cur.bytes (tinyLiteralAfter st)) then
    (.error .fallback, st)
  else
    let stPos := { st with cur := { st.cur with i := tinyLiteralAfter st } }
    let lift := fun (r : Except Fail ObjId × TinyBuilderState) =>
      match r with
      | (.ok o, st') => (.ok o, st')
      | (.error f, st') => (.error (.fail f), st')
    if tinyLiteralFirst st = 0x74 then lift (ops.newTrue stPos)
    else if tinyLiteralFirst st = 0x66 then lift (ops.newFalse stPos)
    else lift (ops.newNone stPos)

/-- The literal leaf preserves the builder invariant and either falls back with
the state untouched or returns one of the three singleton objects with the
cursor advanced over the literal text and the invocation retaining that
singleton. -/
theorem tinyLiteralStep_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (ops : TinyLeafOps S)
    (hspec : TinyLeafOps.Spec S ops) (hinv : TinyInvariant S m0 st) :
    let r := tinyLiteralStep S ops st
    (r.1 = .error .fallback ∧ r.2 = st) ∨
    (∃ o : ObjId,
      r.1 = .ok o ∧
      (o = S.none ∨ o = S.true ∨ o = S.false) ∧
      r.2.cur.i = tinyLiteralAfter st ∧
      r.2.cur.n = st.cur.n ∧
      r.2.cur.bytes = st.cur.bytes ∧
      r.2.doc = st.doc ∧
      r.2.mem = st.mem ∧
      r.2.items = st.items ∧
      r.2.codes = st.codes ∧
      r.2.inv = st.inv.retainCachedModel o ∧
      TinyInvariant S m0 r.2) := by
  unfold tinyLiteralStep
  dsimp only
  by_cases hbound : tinyLiteralAfter st > st.cur.n
  · rw [if_pos hbound]; left; exact ⟨rfl, rfl⟩
  · rw [if_neg hbound]
    by_cases hmatch : (!tinyMatchBytesFrom st.cur.bytes st.cur.i
        (tinyLiteralTextAt st)) = true
    · rw [if_pos hmatch]; left; exact ⟨rfl, rfl⟩
    · rw [if_neg hmatch]
      by_cases hrun : (decide (tinyLiteralAfter st < st.cur.n) &&
          !isRunEnd (st.cur.bytes (tinyLiteralAfter st))) = true
      · rw [if_pos hrun]; left; exact ⟨rfl, rfl⟩
      · rw [if_neg hrun]
        have hle : tinyLiteralAfter st ≤ st.cur.n :=
          Nat.le_of_not_gt hbound
        let stPos := { st with cur := { st.cur with i := tinyLiteralAfter st } }
        have hcur : TinyInvariant S m0 stPos := hinv.cursorPos hle
        by_cases hfirstT : tinyLiteralFirst st = 0x74
        · rw [if_pos hfirstT]
          simp only [hspec.newTrue_eq, hspec.newFalse_eq, hspec.newNone_eq]
          refine Or.inr ⟨S.true, ?_⟩
          refine ⟨by simp, by simp, by simp, by simp, by simp, by simp,
            by simp, by simp, by simp, by simp, ?_⟩
          exact hcur.retainSingleton (multiSafe_true_live hcur.multiSafe)
        · rw [if_neg hfirstT]
          by_cases hfirstF : tinyLiteralFirst st = 0x66
          · rw [if_pos hfirstF]
            simp only [hspec.newTrue_eq, hspec.newFalse_eq, hspec.newNone_eq]
            refine Or.inr ⟨S.false, ?_⟩
            refine ⟨by simp, by simp, by simp, by simp, by simp, by simp,
              by simp, by simp, by simp, by simp, ?_⟩
            exact hcur.retainSingleton (multiSafe_false_live hcur.multiSafe)
          · rw [if_neg hfirstF]
            simp only [hspec.newTrue_eq, hspec.newFalse_eq, hspec.newNone_eq]
            refine Or.inr ⟨S.none, ?_⟩
            refine ⟨by simp, by simp, by simp, by simp, by simp, by simp,
              by simp, by simp, by simp, by simp, ?_⟩
            exact hcur.retainSingleton (multiSafe_none_live hcur.multiSafe)

/-! ## `Tiny.run` for the literal slice -/

theorem tinySkipWsStep_mem (st : TinyBuilderState) :
    (tinySkipWsStep st).mem = st.mem := rfl

theorem tinySkipWsStep_doc (st : TinyBuilderState) :
    (tinySkipWsStep st).doc = st.doc := rfl

theorem tinySkipWsStep_curN (st : TinyBuilderState) :
    (tinySkipWsStep st).cur.n = st.cur.n := rfl

theorem tinySkipWsStep_curBytes (st : TinyBuilderState) :
    (tinySkipWsStep st).cur.bytes = st.cur.bytes := rfl

theorem tinySkipWsStep_items (st : TinyBuilderState) :
    (tinySkipWsStep st).items = st.items := rfl

theorem tinySkipWsStep_codes (st : TinyBuilderState) :
    (tinySkipWsStep st).codes = st.codes := rfl

theorem tinySkipWsStep_inv (st : TinyBuilderState) :
    (tinySkipWsStep st).inv = st.inv := rfl

theorem releaseOne_errRefs_self (s : Invocation) (o : ObjId) :
    (s.releaseOne o).errRefs = s.errRefs := by
  unfold Invocation.errRefs
  rfl

/-- The literal-only run: `skipWs`; `value` restricted to the literal first
bytes `t`, `f`, `n`; `skipWs`; on trailing junk release the value and fall
back; otherwise return the value. -/
def tinyLiteralRun (S : Singletons) (ops : TinyLeafOps S)
    (st : TinyBuilderState) : TinyResult ObjId × TinyBuilderState :=
  let st0 := tinySkipWsStep st
  if st0.cur.i >= st0.cur.n then (.error .fallback, st0)
  else
    let first := st0.cur.bytes st0.cur.i
    if first = 0x74 ∨ first = 0x66 ∨ first = 0x6E then
      let r := tinyLiteralStep S ops st0
      match r.1 with
      | .error e => (.error e, r.2)
      | .ok o =>
          let st1 := r.2
          let st2 := tinySkipWsStep st1
          if st2.cur.i = st2.cur.n then (.ok o, st2)
          else
            let st3 := ops.release o st2
            (.error .fallback, st3)
    else (.error .fallback, st0)

/-- The invariant-preserving source-run contract for the literal slice. -/
structure TinyLiteralRunSound (S : Singletons) (m0 : Mem)
    (st st' : TinyBuilderState) (res : TinyResult ObjId) : Prop where
  outcome : res = .error .fallback ∨ ∃ o, res = .ok o
  singleton : ∀ o, res = .ok o → o = S.none ∨ o = S.true ∨ o = S.false
  frameMem : st'.mem = st.mem
  frameDoc : st'.doc = st.doc
  frameN : st'.cur.n = st.cur.n
  frameBytes : st'.cur.bytes = st.cur.bytes
  frameItems : st'.items = st.items
  frameCodes : st'.codes = st.codes
  successDocCell : ∀ o, res = .ok o →
    ∃ c : Cell, st'.mem.cells st'.doc.prov.id = some c
  errNone : st'.inv.err = none
  invariant : TinyInvariant S m0 st'

theorem tinyLiteralRun_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (ops : TinyLeafOps S)
    (hspec : TinyLeafOps.Spec S ops) (hinv : TinyInvariant S m0 st)
    (hitems : st.items = []) (herrNone : st.inv.err = none) :
    let r := tinyLiteralRun S ops st
    TinyLiteralRunSound S m0 st r.2 r.1 := by
  unfold tinyLiteralRun
  dsimp only
  let st0 := tinySkipWsStep st
  have hst0eq : tinySkipWsStep st = st0 := rfl
  rw [hst0eq]
  have h0inv : TinyInvariant S m0 st0 := tinySkipWsStep_invariant hinv
  have h0mem : st0.mem = st.mem := tinySkipWsStep_mem st
  have h0doc : st0.doc = st.doc := tinySkipWsStep_doc st
  have h0n : st0.cur.n = st.cur.n := tinySkipWsStep_curN st
  have h0bytes : st0.cur.bytes = st.cur.bytes := tinySkipWsStep_curBytes st
  have h0items : st0.items = st.items := tinySkipWsStep_items st
  have h0codes : st0.codes = st.codes := tinySkipWsStep_codes st
  have h0invEq : st0.inv = st.inv := tinySkipWsStep_inv st
  have h0err : st0.inv.err = none := by rw [h0invEq]; exact herrNone
  by_cases hge : st0.cur.i ≥ st0.cur.n
  · rw [if_pos hge]
    exact { outcome := Or.inl rfl
            singleton := by intro o h; simp at h
            frameMem := h0mem, frameDoc := h0doc, frameN := h0n
            frameBytes := h0bytes, frameItems := h0items,
            frameCodes := h0codes
            successDocCell := by intro o h; simp at h
            errNone := h0err, invariant := h0inv }
  · rw [if_neg hge]
    by_cases hfirst : st0.cur.bytes st0.cur.i = 0x74 ∨
        st0.cur.bytes st0.cur.i = 0x66 ∨ st0.cur.bytes st0.cur.i = 0x6E
    · rw [if_pos hfirst]
      have hstep := tinyLiteralStep_contract ops hspec h0inv
      cases hlit : tinyLiteralStep S ops st0 with
      | mk res1 st1 =>
        rw [hlit] at hstep
        dsimp only at hstep
        dsimp only
        rcases hstep with hfall | hok
        · rcases hfall with ⟨hres1, hst1eq⟩
          rw [hres1, hst1eq]
          exact { outcome := Or.inl rfl
                  singleton := by intro o h; simp at h
                  frameMem := h0mem, frameDoc := h0doc, frameN := h0n
                  frameBytes := h0bytes, frameItems := h0items,
                  frameCodes := h0codes
                  successDocCell := by intro x hx; simp at hx
                  errNone := h0err, invariant := h0inv }
        · rcases hok with ⟨o, hres1, hoSingleton, hcurI, hcurN, hcurB,
              hdocE, hmemE, hitemsE, hcodesE, hinvE, hinv1⟩
          rw [hres1]
          dsimp only
          have h1mem : st1.mem = st.mem := by rw [hmemE]; exact h0mem
          have h1doc : st1.doc = st.doc := by rw [hdocE]; exact h0doc
          have h1n : st1.cur.n = st.cur.n := by rw [hcurN]; exact h0n
          have h1bytes : st1.cur.bytes = st.cur.bytes := by
            rw [hcurB]; exact h0bytes
          have h1items : st1.items = st.items := by
            rw [hitemsE]; exact h0items
          have h1codes : st1.codes = st.codes := by
            rw [hcodesE]; exact h0codes
          have h1invEq : st1.inv = st.inv.retainCachedModel o := by
            rw [hinvE, h0invEq]
          have h1err : st1.inv.err = none := by
            rw [h1invEq, retainCachedModel_err]
            exact herrNone
          have h1itemsNil : st1.items = [] := by rw [h1items]; exact hitems
          let st2 := tinySkipWsStep st1
          have hst2eq : tinySkipWsStep st1 = st2 := rfl
          rw [hst2eq]
          have h2inv := tinySkipWsStep_invariant hinv1
          have h2mem : st2.mem = st.mem := by
            rw [show st2 = tinySkipWsStep st1 from rfl, tinySkipWsStep_mem, h1mem]
          have h2doc : st2.doc = st.doc := by
            rw [show st2 = tinySkipWsStep st1 from rfl, tinySkipWsStep_doc, h1doc]
          have h2n : st2.cur.n = st.cur.n := by
            rw [show st2 = tinySkipWsStep st1 from rfl, tinySkipWsStep_curN, h1n]
          have h2bytes : st2.cur.bytes = st.cur.bytes := by
            rw [show st2 = tinySkipWsStep st1 from rfl, tinySkipWsStep_curBytes,
              h1bytes]
          have h2items : st2.items = st.items := by
            rw [show st2 = tinySkipWsStep st1 from rfl, tinySkipWsStep_items,
              h1items]
          have h2codes : st2.codes = st.codes := by
            rw [show st2 = tinySkipWsStep st1 from rfl, tinySkipWsStep_codes,
              h1codes]
          have h2invEq : st2.inv = st.inv.retainCachedModel o := by
            rw [show st2 = tinySkipWsStep st1 from rfl, tinySkipWsStep_inv,
              h1invEq]
          have h2err : st2.inv.err = none := by
            rw [show st2 = tinySkipWsStep st1 from rfl, tinySkipWsStep_inv]
            exact h1err
          have h2itemsNil : st2.items = [] := by
            rw [h2items]; exact hitems
          have hcellDoc : ∃ c : Cell, st2.mem.cells st2.doc.prov.id = some c := by
            have h0pos : 0 < st0.cur.n := by omega
            obtain ⟨c, hc, _, _, _⟩ := h0inv.docReadable 0 h0pos
            refine ⟨c, ?_⟩
            have hmemEq : st2.mem = st0.mem := h2mem.trans h0mem.symm
            have hdocEq : st2.doc = st0.doc := h2doc.trans h0doc.symm
            rw [hmemEq, hdocEq]
            exact hc
          by_cases hend : st2.cur.i = st2.cur.n
          · rw [if_pos hend]
            refine { outcome := Or.inr ⟨o, rfl⟩
                     singleton := by
                       intro x hx
                       injection hx with hox
                       subst hox
                       exact hoSingleton
                     frameMem := h2mem, frameDoc := h2doc, frameN := h2n
                     frameBytes := h2bytes, frameItems := h2items
                     frameCodes := h2codes
                     successDocCell := by intro x hx; exact hcellDoc
                     errNone := h2err, invariant := h2inv }
          · rw [if_neg hend]
            rw [hspec.release_eq]
            have hlive0 : st.inv.heap.live o = true := by
              rcases hoSingleton with h | h | h
              · rw [h]; exact multiSafe_none_live hinv.multiSafe
              · rw [h]; exact multiSafe_true_live hinv.multiSafe
              · rw [h]; exact multiSafe_false_live hinv.multiSafe
            have hocc := retainCachedModel_owned_occurs_all hlive0 o
            have hpos : 0 < (st.inv.retainCachedModel o).owned.occurs o := by
              rw [hocc]
              simp
            have hown : o ∈ st2.inv.owned := by
              rw [h2invEq]
              exact mem_of_occurs_pos_local hpos
            have herr : o ∉ st2.inv.errRefs := by
              unfold Invocation.errRefs
              rw [h2err]
              simp
            have h3inv := h2inv.releaseWithEmptyItems h2itemsNil hown herr
            have h3err : ({ st2 with inv := st2.inv.releaseOne o } :
                TinyBuilderState).inv.err = none := by
              change st2.inv.err = none
              exact h2err
            refine { outcome := Or.inl rfl
                     singleton := by intro x hx; simp at hx
                     frameMem := h2mem, frameDoc := h2doc, frameN := h2n
                     frameBytes := h2bytes, frameItems := h2items
                     frameCodes := h2codes
                     successDocCell := by intro x hx; simp at hx
                     errNone := h3err, invariant := h3inv }
    · rw [if_neg hfirst]
      exact { outcome := Or.inl rfl
              singleton := by intro o h; simp at h
              frameMem := h0mem, frameDoc := h0doc, frameN := h0n
              frameBytes := h0bytes, frameItems := h0items,
              frameCodes := h0codes
              successDocCell := by intro o h; simp at h
              errNone := h0err, invariant := h0inv }

/-! ## The exported `TinyMaterializeOps` witness -/

/-- A concrete three-singleton assignment for the literal pilot. -/
def tinySingletons : Singletons :=
  { none := 0, true := 1, false := 2 }

/-- The initial CPython heap: the three singleton cells and nothing else. -/
def tinyInitialHeap : Heap :=
  [ (0, { obj := .none, refcnt := 1, immortal := true }),
    (1, { obj := .bool true, refcnt := 1, immortal := true }),
    (2, { obj := .bool false, refcnt := 1, immortal := true }) ]

def tinyInitialInvocation : Invocation :=
  { heap := tinyInitialHeap, owned := [], borrowed := [], err := none }

theorem tinyInitialInvocation_multiSafe :
    Invocation.MultiSafe tinySingletons tinyInitialInvocation := by
  decide

/-- The builder state at entry to `materializeTiny` for the literal slice. -/
def tinyLiteralStart (m : Mem) (doc : Ptr) (n : Nat) : TinyBuilderState :=
  { doc := doc, cur := tinyCursorOfMem m doc n, inv := tinyInitialInvocation,
    mem := m, items := [], codes := [] }

theorem tinyLiteralStart_invariant {m : Mem} {doc : Ptr} {n : Nat}
    (hwf : m.WF) (hread : ∀ i, i < n → doc.Readable m i) :
    TinyInvariant tinySingletons m (tinyLiteralStart m doc n) := by
  refine ⟨tinyInitialInvocation_multiSafe, hwf, rfl, hread, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    simp [tinyLiteralStart, slotIds] at ho

/-- The literal-slice exported `TinyMaterializeOps` built by the core
`tinyMaterializeOpsOfRun` composition. -/
def tinyLiteralOps : TinyMaterializeOps :=
  tinyMaterializeOpsOfRun tinySingletons
    (shippedTinyLeafOps tinySingletons).clearError
    tinyLiteralStart
    (tinyLiteralRun tinySingletons (shippedTinyLeafOps tinySingletons))

theorem shippedTinyLeaf_portfolio_contracts :
    TinyLeafContracts tinySingletons
      ((shippedTinyLeafOps tinySingletons).toPortfolio) :=
  (shippedTinyLeafOps tinySingletons).toPortfolio_contracts
    (shippedTinyLeafOps_spec tinySingletons)

theorem tinyLiteralStart_framework (m : Mem) (doc : Ptr) (n : Nat)
    (hwf : m.WF) (hread : ∀ i, i < n → doc.Readable m i) :
    let st := tinyLiteralStart m doc n
    TinyInvariant tinySingletons m st ∧ st.doc = doc ∧ st.mem = m := by
  dsimp only
  exact ⟨tinyLiteralStart_invariant hwf hread, rfl, rfl⟩

theorem tinyLiteralRun_framework (m : Mem) (doc : Ptr) (n : Nat)
    (hwf : m.WF) (hread : ∀ i, i < n → doc.Readable m i) :
    let st := tinyLiteralStart m doc n
    TinyRunContract tinySingletons m st
      (tinyLiteralRun tinySingletons (shippedTinyLeafOps tinySingletons) st).2
      (tinyLiteralRun tinySingletons (shippedTinyLeafOps tinySingletons) st).1 := by
  let st := tinyLiteralStart m doc n
  have hinv : TinyInvariant tinySingletons m st :=
    tinyLiteralStart_invariant hwf hread
  have h := tinyLiteralRun_contract (S := tinySingletons) (m0 := m)
    (st := st) (shippedTinyLeafOps tinySingletons)
    (shippedTinyLeafOps_spec tinySingletons) hinv rfl rfl
  dsimp only at h
  exact { outcome := by
            rcases h.outcome with hf | ⟨o, ho⟩
            · exact Or.inl ⟨.fallback, hf⟩
            · exact Or.inr ⟨o, ho⟩
          frameMem := h.frameMem
          frameDoc := h.frameDoc
          successDocCell := h.successDocCell
          invariant := h.invariant }

/-- The literal leaf's `clearError` step frames M1 memory. -/
theorem tinyLiteralClear_framework (st : TinyBuilderState) :
    ((shippedTinyLeafOps tinySingletons).clearError st).mem = st.mem := rfl

/-- Admissibility of the concrete literal-slice `TinyMaterializeOps` witness,
derived from the reusable `tinyMaterializeOpsOfRun` wrapper theorem. -/
theorem tinyLiteralOps_admissible : tinyLiteralOps.Admissible :=
  tinyMaterializeOpsOfRun_admissible
    (shippedTinyLeafOps tinySingletons).clearError
    tinyLiteralStart
    (tinyLiteralRun tinySingletons (shippedTinyLeafOps tinySingletons))
    tinyLiteralStart_framework tinyLiteralClear_framework
    tinyLiteralRun_framework

/-- Non-vacuity witness for the literal source model: the exact document
`true` is accepted with the `True` singleton. -/
def tinyWitnessDocPtr : Ptr :=
  { prov := ⟨0, 0⟩, offset := 0, width := 1, isConst := true,
    borrowed := false }

def tinyWitnessBytes (b : List UInt8) : Nat → UInt8 :=
  fun k => b.getD k 0

def tinyWitnessState (b : List UInt8) : TinyBuilderState :=
  { doc := tinyWitnessDocPtr
    cur := { bytes := tinyWitnessBytes b, n := b.length, i := 0 }
    inv := tinyInitialInvocation
    mem := Mem.empty
    items := []
    codes := [] }

theorem witness_tinyLiteralStep_true :
    (tinyLiteralStep tinySingletons (shippedTinyLeafOps tinySingletons)
      (tinyWitnessState [0x74, 0x72, 0x75, 0x65])).1 =
      .ok tinySingletons.true := by
  simp [tinyLiteralStep, tinyLiteralAfter, tinyLiteralTextAt,
    tinyLiteralFirst, tinyLiteralTextFor, tinyMatchBytesFrom,
    tinyWitnessState, tinyWitnessBytes, tinyWitnessDocPtr,
    shippedTinyLeafOps, tinySingletons]

/-- The mismatching-token fallback path is reachable in the source model and
leaves the state unchanged; the trailing-junk release path is covered
symbolically by `tinyLiteralRun_contract`. -/
theorem witness_tinyLiteralStep_reject :
    tinyLiteralStep tinySingletons (shippedTinyLeafOps tinySingletons)
      (tinyWitnessState [0x74, 0x72, 0x75, 0x78]) =
      (.error .fallback, tinyWitnessState [0x74, 0x72, 0x75, 0x78]) := by
  simp [tinyLiteralStep, tinyLiteralAfter, tinyLiteralTextAt,
    tinyLiteralFirst, tinyLiteralTextFor, tinyMatchBytesFrom,
    tinyWitnessState, tinyWitnessBytes, tinyWitnessDocPtr,
    shippedTinyLeafOps, tinySingletons]

theorem tinySkipWsAux_stop (bytes : Nat → UInt8) (n fuel i : Nat)
    (h : ¬ (i < n ∧ tinyIsWs (bytes i) = true)) :
    tinySkipWsAux bytes n fuel i = i := by
  cases fuel with
  | zero => rfl
  | succ f => simp [tinySkipWsAux, h]

theorem tinySkipWsModel_of_not_ws (bytes : Nat → UInt8) (n i : Nat)
    (h : ¬ (i < n ∧ tinyIsWs (bytes i) = true)) :
    tinySkipWsModel bytes n i = i := by
  unfold tinySkipWsModel
  exact tinySkipWsAux_stop bytes n (n - i + 1) i h

theorem tinySkipWsModel_at_end (bytes : Nat → UInt8) (n : Nat) :
    tinySkipWsModel bytes n n = n := by
  apply tinySkipWsModel_of_not_ws
  intro h
  exact absurd h.1 (Nat.lt_irrefl n)

theorem tinySkipWsStep_eq_self (st : TinyBuilderState)
    (h : tinySkipWsModel st.cur.bytes st.cur.n st.cur.i = st.cur.i) :
    tinySkipWsStep st = st := by
  simp [tinySkipWsStep, h]

/-- The `literal` slice accepts the exact byte text `true` at cursor `i = 0`
and advances to index `4`, retaining the `True` singleton. -/
theorem tinyLiteralStep_true_of_bytes {S : Singletons} {ops : TinyLeafOps S}
    (hspec : TinyLeafOps.Spec S ops) {st : TinyBuilderState}
    (hi : st.cur.i = 0) (hn : st.cur.n = 4)
    (hb0 : st.cur.bytes 0 = 0x74) (hb1 : st.cur.bytes 1 = 0x72)
    (hb2 : st.cur.bytes 2 = 0x75) (hb3 : st.cur.bytes 3 = 0x65) :
    tinyLiteralStep S ops st =
      (.ok S.true,
        { st with
          cur := { st.cur with i := 4 },
          inv := st.inv.retainCachedModel S.true }) := by
  have hfirst : tinyLiteralFirst st = 0x74 := by
    simp [tinyLiteralFirst, hi, hb0]
  have htext : tinyLiteralTextAt st = [0x74, 0x72, 0x75, 0x65] := by
    simp [tinyLiteralTextAt, hfirst, tinyLiteralTextFor]
  have hafter : tinyLiteralAfter st = 4 := by
    simp [tinyLiteralAfter, htext, hi]
  have hmatch : tinyMatchBytesFrom st.cur.bytes st.cur.i (tinyLiteralTextAt st) = true := by
    rw [htext]
    rw [tinyMatchBytesFrom_iff]
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      simp at hk
      omega
    rcases hk' with rfl | rfl | rfl | rfl <;>
      simp [hi, hb0, hb1, hb2, hb3]
  unfold tinyLiteralStep
  dsimp only
  rw [hafter, hn]
  rw [if_neg (by omega)]
  rw [if_neg (by rw [hmatch]; simp)]
  rw [if_neg (by simp)]
  rw [if_pos hfirst]
  simp [hspec.newTrue_eq]

theorem tinyLiteralRun_true_of_bytes {S : Singletons} {ops : TinyLeafOps S}
    (hspec : TinyLeafOps.Spec S ops) {st : TinyBuilderState}
    (hi : st.cur.i = 0) (hn : st.cur.n = 4)
    (hnotws : tinyIsWs (st.cur.bytes 0) = false)
    (hb0 : st.cur.bytes 0 = 0x74) (hb1 : st.cur.bytes 1 = 0x72)
    (hb2 : st.cur.bytes 2 = 0x75) (hb3 : st.cur.bytes 3 = 0x65) :
    (tinyLiteralRun S ops st).1 = .ok S.true := by
  have hskip0 : tinySkipWsModel st.cur.bytes st.cur.n st.cur.i = st.cur.i := by
    rw [hi]
    apply tinySkipWsModel_of_not_ws
    simp [hn, hnotws]
  have hskipStep : tinySkipWsStep st = st := tinySkipWsStep_eq_self st hskip0
  have hlit := tinyLiteralStep_true_of_bytes (S := S) (ops := ops) hspec
    hi hn hb0 hb1 hb2 hb3
  unfold tinyLiteralRun
  dsimp only
  rw [hskipStep]
  rw [if_neg (by rw [hi, hn]; omega)]
  rw [if_pos (by left; rw [hi, hb0])]
  rw [hlit]
  dsimp only
  have hskipEnd :
      (tinySkipWsStep
        { st with
          cur := { st.cur with i := 4 }
          inv := st.inv.retainCachedModel S.true }).cur.i = 4 ∧
      (tinySkipWsStep
        { st with
          cur := { st.cur with i := 4 }
          inv := st.inv.retainCachedModel S.true }).cur.n = 4 := by
    constructor
    · simp [tinySkipWsStep, tinySkipWsModel_at_end, hn]
    · simp [tinySkipWsStep, tinySkipWsModel_at_end, hn]
  rw [if_pos (by rw [hskipEnd.1, hskipEnd.2])]

/-- A concrete M1 document arena carrying `bytes` at a borrowed cell. -/
def tinyDocArena (bytes : List UInt8) : Ptr × Mem :=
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
  (p, a.2.setCell p.prov.id c)

theorem tinyDocArena_wf (bytes : List UInt8) : (tinyDocArena bytes).2.WF := by
  unfold tinyDocArena
  have hwf0 : (Mem.empty.alloc bytes.length .borrowed).2.WF :=
    Mem.alloc_wf Mem.empty_WF bytes.length .borrowed
  obtain ⟨c0, hc0, hgen0, _⟩ := Mem.alloc_cell Mem.empty bytes.length .borrowed
  refine Mem.setCell_wf (c := c0) hwf0 ?_ ?_
  · exact hc0
  · exact hgen0.symm

theorem tinyDocArena_readable (bytes : List UInt8) (i : Nat)
    (hi : i < bytes.length) :
    (tinyDocArena bytes).1.Readable (tinyDocArena bytes).2 i := by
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
  refine ⟨c, ?_, rfl, ?_, ?_⟩
  · show (a.2.setCell p.prov.id c).cells p.prov.id = some c
    simp [Mem.setCell]
  · show p.offset + i * p.width + p.width ≤ c.extent
    have hoff : p.offset = 0 := Mem.alloc_ptr_offset Mem.empty bytes.length .borrowed
    have hwid : p.width = 1 := Mem.alloc_ptr_width Mem.empty bytes.length .borrowed
    show p.offset + i * p.width + p.width ≤ bytes.length
    rw [hoff, hwid]
    omega
  · intro k hk
    show c.init (p.offset + i * p.width + k) = true
    have hoff : p.offset = 0 := Mem.alloc_ptr_offset Mem.empty bytes.length .borrowed
    have hwid : p.width = 1 := Mem.alloc_ptr_width Mem.empty bytes.length .borrowed
    show decide (p.offset + i * p.width + k < bytes.length) = true
    have hk0 : k = 0 := by
      rw [hwid] at hk
      omega
    subst hk0
    rw [hoff, hwid]
    simp
    omega

theorem tinyDocArena_byte (bytes : List UInt8) (k : Nat)
    (hk : k < bytes.length) :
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

/-- Non-vacuity of the exported literal witness: on a concrete M1 document
`true`, `tinyLiteralOps` returns a fresh handle rather than the fallback. -/
theorem witness_tinyLiteralOps_accepts_true :
    ∃ v : Ptr,
      (tinyLiteralOps.call (tinyDocArena [0x74, 0x72, 0x75, 0x65]).2
        (tinyDocArena [0x74, 0x72, 0x75, 0x65]).1 4).1 = some v := by
  let bytes : List UInt8 := [0x74, 0x72, 0x75, 0x65]
  let arena := tinyDocArena bytes
  let st := tinyLiteralStart arena.2 arena.1 4
  have hread : ∀ i, i < 4 → arena.1.Readable arena.2 i := by
    intro i hi
    exact tinyDocArena_readable bytes i hi
  have hstart : TinyInvariant tinySingletons arena.2 st :=
    tinyLiteralStart_invariant (tinyDocArena_wf bytes) hread
  have hb0 : st.cur.bytes 0 = 0x74 := by
    show utf8MemByte arena.1 arena.2 0 = 0x74
    rw [tinyDocArena_byte bytes 0 (by decide)]
    rfl
  have hb1 : st.cur.bytes 1 = 0x72 := by
    show utf8MemByte arena.1 arena.2 1 = 0x72
    rw [tinyDocArena_byte bytes 1 (by decide)]
    rfl
  have hb2 : st.cur.bytes 2 = 0x75 := by
    show utf8MemByte arena.1 arena.2 2 = 0x75
    rw [tinyDocArena_byte bytes 2 (by decide)]
    rfl
  have hb3 : st.cur.bytes 3 = 0x65 := by
    show utf8MemByte arena.1 arena.2 3 = 0x65
    rw [tinyDocArena_byte bytes 3 (by decide)]
    rfl
  have hnotws : tinyIsWs (st.cur.bytes 0) = false := by
    rw [hb0]
    rfl
  have hrun : (tinyLiteralRun tinySingletons
      (shippedTinyLeafOps tinySingletons) st).1 = .ok tinySingletons.true :=
    tinyLiteralRun_true_of_bytes (shippedTinyLeafOps_spec tinySingletons)
      rfl rfl hnotws hb0 hb1 hb2 hb3
  have hsound := tinyLiteralRun_contract (S := tinySingletons) (m0 := arena.2)
    (st := st) (shippedTinyLeafOps tinySingletons)
    (shippedTinyLeafOps_spec tinySingletons) hstart rfl rfl
  dsimp only at hsound
  have hframe : (tinyLiteralRun tinySingletons
      (shippedTinyLeafOps tinySingletons) st).2.mem = arena.2 := by
    rw [hsound.frameMem]
    rfl
  refine ⟨(tinyAllocHandle arena.2 tinySingletons.true).1, ?_⟩
  unfold tinyLiteralOps tinyMaterializeOpsOfRun
  have hle : ¬ tinyBoundBytes < 4 := by simp [tinyBoundBytes]
  simp only [if_neg hle]
  change (match (tinyLiteralRun tinySingletons
    (shippedTinyLeafOps tinySingletons) st).1 with
    | .ok o =>
        let h := tinyAllocHandle
          (tinyLiteralRun tinySingletons (shippedTinyLeafOps tinySingletons) st).2.mem o
        (some h.1, h.2)
    | .error _ =>
        let stc := (shippedTinyLeafOps tinySingletons).clearError
          (tinyLiteralRun tinySingletons (shippedTinyLeafOps tinySingletons) st).2
        (none, stc.mem)).1 =
    some (tinyAllocHandle arena.2 tinySingletons.true).1
  rw [hrun]
  simp only
  change (some (tinyAllocHandle
    (tinyLiteralRun tinySingletons (shippedTinyLeafOps tinySingletons) st).2.mem
      tinySingletons.true).1) =
    some (tinyAllocHandle arena.2 tinySingletons.true).1
  rw [hframe]

#print axioms tinyLiteralStep_contract
#print axioms tinyLiteralRun_contract
#print axioms tinyLiteralOps_admissible
#print axioms witness_tinyLiteralOps_accepts_true
#print axioms witness_tinyLiteralStep_true
#print axioms witness_tinyLiteralStep_reject

end Zjson.MemoryBridge
