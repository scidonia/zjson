/-
Source-level contracts for the numeric lexeme constructors `cString`,
`newBigInt` and `newFloatLexeme` of `zigolean_dom.zig`.

`cString` copies `len` document bytes into the scratch frame and terminates
them with a zero byte; `newBigInt` hands that C string to
`PyLong_FromString` at base 10, and `newFloatLexeme` hands it to
`PyOS_string_to_double`, checks `PyErr_Occurred`, and wraps the double with
`PyFloat_FromDouble`.  This module pins the exact inclusive source slices and
states and proves the scratch transition, call wiring and ownership/lifetime
obligations.

The `newBigInt` and `newFloatLexeme` wall rows in
`BuilderSourceWalls/DomConstructors.lean` remain exact walls: the CPython
contracts `longFromString` and `stringToDouble` abstract the numeric result
(any well-formed integer or any float) and do not tie it to the bytes at the
passed pointer, so exact conversion denotation is not established here.
-/
import Zjson.MemoryBridge.UnicodeSourceContracts
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.LocalAlloc
import Zjson.CPython.Api
import Zjson.CPython.ApiChecks
import Zjson.Python.FloatGlue

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Exact source-slice text pins -/

/-- The three pinned lexeme source slices, with their exact inclusive line
texts. The `#eval` below reads the working file and fails elaboration on any
mismatch. -/
def builderLexemeSourceSliceTexts : List (String × String × Nat × Nat × String) :=
  [ ("cString", "python/src/zigolean_dom.zig", 956, 962,
      "fn cString(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail![*:0]const u8 {\n    const buf = try scratch.ensure(len + 1);\n    const p = doc + start;\n    @memcpy(buf[0..len], p[0..len]);\n    buf[len] = 0;\n    return @ptrCast(buf.ptr);\n}")
  , ("newBigInt", "python/src/zigolean_dom.zig", 1000, 1003,
      "pub fn newBigInt(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail!*PyObject {\n    const z = try cString(doc, start, len, scratch);\n    return PyLong_FromString(z, null, 10) orelse error.PyError;\n}")
  , ("newFloatLexeme", "python/src/zigolean_dom.zig", 1007, 1012,
      "pub fn newFloatLexeme(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail!*PyObject {\n    const z = try cString(doc, start, len, scratch);\n    const d = PyOS_string_to_double(z, null, null);\n    if (PyErr_Occurred() != null) return error.PyError;\n    return newFloat(d);\n}")
  ]

private def builderLexemeJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ builderLexemeJoinLines xs

private def builderLexemeSliceText? (src : String) (startLine endLine : Nat) : Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (builderLexemeJoinLines seg) else none

#eval do
  for entry in builderLexemeSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match builderLexemeSliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"Builder lexeme source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"Builder lexeme source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  let scratchOk := sourceSlices.any (fun s =>
    s.path == "python/src/zigolean_dom.zig" && s.symbol == "Scratch.ensure" &&
      s.startLine == 199 && s.endLine == 214 &&
      s.sliceSha256 == "2623ee9ae7fdca4a59b82069546c8210bf3dffe092efd3a8efbd06e2007caefe")
  if !scratchOk then
    throw (IO.userError "Builder lexeme SourceSlices Scratch.ensure pin missing or changed")
  IO.println s!"Builder lexeme source slice texts: {builderLexemeSourceSliceTexts.length} rows, all exact inclusive line texts match; Scratch.ensure pin present"

theorem builderLexemeSourceSliceTexts_length :
    builderLexemeSourceSliceTexts.length = 3 := by decide

/-! ## `cString` model -/

def cStringDocSlice (m : Mem) (doc : Ptr) (start len : Nat) : List UInt8 :=
  (List.range len).map (fun k => memByte m doc (doc.offset + (start + k) * doc.width))

def cStringBufferByte (m : Mem) (inline : Nat → UInt8) (slot : Option Ptr) (i : Nat) : UInt8 :=
  match slot with
  | none => inline i
  | some p => memByte m p (p.offset + i * p.width)

def CStringContentAt (m : Mem) (inline : Nat → UInt8) (slot : Option Ptr)
    (doc : Ptr) (start len : Nat) : Prop :=
  let content := cStringDocSlice m doc start len ++ [0]
  (∀ i, i < content.length → cStringBufferByte m inline slot i = content.getD i 0) ∧
    cStringBufferByte m inline slot len = 0

def cStringInlineWrite (inline : Nat → UInt8) (content : List UInt8) : Nat → UInt8 :=
  fun i => if i < content.length then content.getD i 0 else inline i

def cStringHeapFinish (p doc : Ptr) (start len : Nat) (m : Mem) : Except Fault Mem :=
  match copyRange p doc 0 start len m with
  | .error f => .error f
  | .ok m1 => match p.store? m1 len 0 with
      | .error f => .error f
      | .ok m2 => .ok m2

private theorem memByte_cells_congr {m m' : Mem} {p : Ptr} {idx : Nat}
    (h : m'.cells p.prov.id = m.cells p.prov.id) :
    memByte m' p idx = memByte m p idx := by
  unfold memByte
  rw [h]

private theorem memByte_store_of_outside {m m' : Mem} {p : Ptr} {i v idx : Nat}
    (h : p.store? m i v = .ok m')
    (hout : ¬ (p.offset + i * p.width ≤ idx ∧
      idx < p.offset + i * p.width + p.width)) :
    memByte m' p idx = memByte m p idx := by
  obtain ⟨c, hl, _, _, _, hm'⟩ := Ptr.store?_ok_shape h
  rw [hm']
  unfold memByte
  rw [show (m.setCell p.prov.id
      (c.writeBytes (p.offset + i * p.width) v p.width)).cells p.prov.id =
      some (c.writeBytes (p.offset + i * p.width) v p.width) by simp [Mem.setCell]]
  rw [hl]
  simp only
  have hnot : ¬ (idx < p.offset + i * p.width + p.width ∧
      p.offset + i * p.width ≤ idx) := by
    intro hh; exact hout ⟨hh.2, hh.1⟩
  simp [Cell.writeBytes, hnot]

private theorem memByte_store_at_width_one {m m' : Mem} {p : Ptr} {i v : Nat}
    (h : p.store? m i v = .ok m') (hw : p.width = 1) :
    memByte m' p (p.offset + i * p.width) = UInt8.ofNat v := by
  obtain ⟨c, hl, _, _, _, hm'⟩ := Ptr.store?_ok_shape h
  rw [hm']
  unfold memByte
  rw [show (m.setCell p.prov.id
      (c.writeBytes (p.offset + i * p.width) v p.width)).cells p.prov.id =
      some (c.writeBytes (p.offset + i * p.width) v p.width) by simp [Mem.setCell]]
  simp only
  exact Cell.writeBytes_bytes_self (by omega) c (p.offset + i * p.width) v

private theorem cStringDocSlice_length (m : Mem) (doc : Ptr) (start len : Nat) :
    (cStringDocSlice m doc start len).length = len := by
  simp [cStringDocSlice]

private theorem cStringDocSlice_getD {m : Mem} {doc : Ptr} {start len j : Nat}
    (hj : j < len) :
    (cStringDocSlice m doc start len).getD j 0 =
      memByte m doc (doc.offset + (start + j) * doc.width) := by
  rw [List.getD_eq_getElem?_getD]
  have hslice : (cStringDocSlice m doc start len)[j]? =
      some (memByte m doc (doc.offset + (start + j) * doc.width)) := by
    simp only [cStringDocSlice, List.getElem?_map]
    rw [List.getElem?_range (by omega)]
    rfl
  rw [hslice]
  simp

private theorem cStringContent_getD_lt {m : Mem} {doc : Ptr} {start len i : Nat}
    (hi : i < len) :
    (cStringDocSlice m doc start len ++ [0]).getD i 0 =
      memByte m doc (doc.offset + (start + i) * doc.width) := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : i < (cStringDocSlice m doc start len).length := by
    rw [cStringDocSlice_length]; exact hi
  rw [List.getElem?_append_left hlen]
  rw [← List.getD_eq_getElem?_getD]
  exact cStringDocSlice_getD hi

private theorem cStringContent_getD_len (m : Mem) (doc : Ptr) (start len : Nat) :
    (cStringDocSlice m doc start len ++ [0]).getD len 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append]
  have hnot : ¬ len < (cStringDocSlice m doc start len).length := by
    rw [cStringDocSlice_length]; omega
  rw [if_neg hnot]
  have hsub : len - (cStringDocSlice m doc start len).length = 0 := by
    rw [cStringDocSlice_length]; omega
  rw [hsub]
  simp

private theorem cStringHeapFinish_spec {p doc : Ptr} {start len : Nat} {m : Mem}
    (hwf : m.WF) (hdocW : doc.width = 1)
    (hread : ∀ k, k < len → doc.Readable m (start + k))
    (hpOff : p.offset = 0) (hpW : p.width = 1) (hpC : p.isConst = false)
    (hpCell : ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      len + 1 ≤ c.extent)
    (hid : p.prov.id ≠ doc.prov.id) :
    ∃ m' : Mem,
      cStringHeapFinish p doc start len m = .ok m' ∧ m'.WF ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < len →
        memByte m' p (p.offset + (0 + j) * p.width) =
          memByte m doc (doc.offset + (start + j) * doc.width)) ∧
      memByte m' p (p.offset + len * p.width) = 0 ∧
      (∃ c c', m.cells p.prov.id = some c ∧ m'.cells p.prov.id = some c' ∧
        c'.gen = c.gen ∧ c'.extent = c.extent ∧ c'.owner = c.owner ∧
        c'.refs = c.refs ∧ c'.borrows = c.borrows) := by
  obtain ⟨c, hc, hgen, hext⟩ := hpCell
  have hdst : ∀ j, j < len → p.InBounds m (0 + j) := by
    intro j hj
    refine ⟨c, hc, hgen, ?_⟩
    rw [hpOff, hpW]
    omega
  obtain ⟨m1, hcopy, hwf1, hother1, hcontent, hmeta⟩ :=
    copyRange_content (dst := p) (src := doc) (db := 0) (sb := start) (n := len)
      hid hpW hpC hdocW hwf hread hdst
  obtain ⟨c1, hc1, hgen1, hext1, hown1, hrefs1, hbors1⟩ := hmeta c hc
  have hbnd1 : p.InBounds m1 len := by
    refine ⟨c1, hc1, ?_, ?_⟩
    · rw [hgen1]; exact hgen
    · rw [hpOff, hpW, hext1]; omega
  have hW : p.Writable m1 len := ⟨hpC, hbnd1⟩
  obtain ⟨m2, hstore⟩ := Ptr.writable_store (v := 0) hW
  have hfin : cStringHeapFinish p doc start len m = .ok m2 := by
    simp [cStringHeapFinish, hcopy, hstore]
  have hframe : ∀ id : AllocId, id ≠ p.prov.id → m2.cells id = m.cells id := by
    intro id hid'
    rw [Ptr.store_cells_other hstore hid']
    exact hother1 id hid'
  have hbytes : ∀ j, j < len →
      memByte m2 p (p.offset + (0 + j) * p.width) =
        memByte m doc (doc.offset + (start + j) * doc.width) := by
    intro j hj
    have hout : ¬ (p.offset + len * p.width ≤ p.offset + (0 + j) * p.width ∧
        p.offset + (0 + j) * p.width < p.offset + len * p.width + p.width) := by
      intro hcon
      rw [hpOff, hpW] at hcon
      omega
    calc memByte m2 p (p.offset + (0 + j) * p.width)
        = memByte m1 p (p.offset + (0 + j) * p.width) :=
            memByte_store_of_outside hstore hout
      _ = memByte m doc (doc.offset + (start + j) * doc.width) := hcontent j hj
  have hnul : memByte m2 p (p.offset + len * p.width) = 0 := by
    have hinside := memByte_store_at_width_one hstore hpW (i := len) (v := 0)
    simpa using hinside
  obtain ⟨c2, hc2, hgen2, hext2, hown2, hrefs2, hbors2⟩ := Ptr.store?_meta hstore hc1
  refine ⟨m2, hfin, Ptr.store_wf hwf1 hstore, hframe, hbytes, hnul, ?_⟩
  exact ⟨c, c2, hc, hc2, hgen2.trans hgen1, hext2.trans hext1,
    hown2.trans hown1, hrefs2.trans hrefs1, hbors2.trans hbors1⟩

private theorem scratchEnsure_ok_some_origin {A : AllocOp} (hA : A.Admissible)
    {m m' : Mem} {s s' : ScratchState} {len : Nat} {p : Ptr}
    (hwf : m.WF) (hswf : s.WF m)
    (h : scratchEnsure A m s len = .ok (some p) s' m') :
    (s.ptr = some p ∧ s' = s ∧ m' = m) ∨
      (s.ptr ≠ some p ∧ m.cells p.prov.id = none) := by
  unfold scratchEnsure at h
  by_cases hfit : len ≤ s.residentCap
  · rw [if_pos hfit] at h
    injection h with h1 h2 h3
    exact Or.inl ⟨h1, h2.symm, h3.symm⟩
  · rw [if_neg hfit] at h
    dsimp only at h
    cases hg : growCapAux (len + 1) (if s.cap = 0 then scratchInlineCap else s.cap) len with
    | none => simp [hg] at h
    | some nc =>
        simp only [hg] at h
        cases ha : A.alloc m nc with
        | none => simp [ha] at h
        | some pm =>
            cases pm with
            | mk p0 m0 =>
                simp only [ha] at h
                obtain ⟨_, _, _, _, _, hfresh, _⟩ := hA m nc p0 m0 hwf ha
                cases hs : s.ptr with
                | none =>
                    simp only [hs] at h
                    injection h with hp _ _
                    have hpq : p0 = p := Option.some.inj hp
                    subst p0
                    exact Or.inr ⟨by simp [hs], hfresh⟩
                | some old =>
                    simp only [hs] at h
                    injection h with hp _ _
                    have hpq : p0 = p := Option.some.inj hp
                    subst p0
                    have hswf' := ScratchState.WF_some hswf hs
                    obtain ⟨_, _, _, _, _, _, cold, hcold, _⟩ := hswf'
                    have hne : old.prov.id ≠ p.prov.id := by
                      intro hEq
                      have hsome : m.cells p.prov.id = some cold := by
                        rw [← hEq]; exact hcold
                      rw [hfresh] at hsome
                      cases hsome
                    refine Or.inr ⟨?_, hfresh⟩
                    intro hsp
                    have hold : old = p := Option.some.inj hsp
                    rw [hold] at hne
                    exact hne rfl

inductive CStringOutcome where
  | fail (mem : Mem) (state : ScratchState) (inline : Nat → UInt8)
  | ok (slot : Option Ptr) (state : ScratchState) (mem : Mem)
       (inline : Nat → UInt8) (content : List UInt8)
  | fault (fault : Fault)

def cStringSource (A : AllocOp) (m : Mem) (s : ScratchState) (inline : Nat → UInt8)
    (doc : Ptr) (start len : Nat) : CStringOutcome :=
  let content := cStringDocSlice m doc start len ++ [0]
  match scratchEnsure A m s (len + 1) with
  | .fail m' => .fail m' s inline
  | .ok slot s' m1 => match slot with
      | none => .ok none s' m1 (cStringInlineWrite inline content) content
      | some p => match cStringHeapFinish p doc start len m1 with
          | .ok m' => .ok (some p) s' m' inline content
          | .error f => .fault f

def cStringPtrScalar (slot : Option Ptr) : Int :=
  match slot with
  | none => 1
  | some p => ((Ptr.rawRepr p + 1 : Nat) : Int)

theorem cStringPtrScalar_pos (slot : Option Ptr) : 0 < cStringPtrScalar slot := by
  cases slot with
  | none => simp [cStringPtrScalar]
  | some p =>
      simp only [cStringPtrScalar]
      exact_mod_cast Nat.succ_pos (Ptr.rawRepr p)

theorem cStringSource_contract {A : AllocOp} (hA : A.Admissible)
    {m : Mem} {s : ScratchState} {inline : Nat → UInt8}
    {doc : Ptr} {start len : Nat}
    (hwf : m.WF) (hswf : s.WF m) (hdocW : doc.width = 1)
    (hread : ∀ k, k < len → doc.Readable m (start + k))
    (hnoalias : ∀ p, s.ptr = some p → doc.prov.id ≠ p.prov.id)
    (hlen : len + 1 ≤ maxUsize) :
    let out := cStringSource A m s inline doc start len
    (∀ f, out ≠ CStringOutcome.fault f) ∧
    (∀ m' s' inline', out = .fail m' s' inline' →
      m' = m ∧ s' = s ∧ inline' = inline ∧
      scratchEnsure A m s (len + 1) = .fail m ∧ m.WF ∧ s.WF m) ∧
    (∀ slot s' m' inline' content, out = .ok slot s' m' inline' content →
      content = cStringDocSlice m doc start len ++ [0] ∧
      content.length = len + 1 ∧ content.getD len 0 = 0 ∧
      m'.WF ∧ s'.WF m' ∧
      m'.cells doc.prov.id = m.cells doc.prov.id ∧
      (∀ j, j < len →
        memByte m' doc (doc.offset + (start + j) * doc.width) =
          memByte m doc (doc.offset + (start + j) * doc.width)) ∧
      CStringContentAt m' inline' slot doc start len ∧
      (∀ p, slot = some p →
        p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
        ∃ c : Cell, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
          c.owner = .zig ∧ c.extent = s'.cap ∧ c.refs = 0 ∧ c.borrows = 0) ∧
      (slot = none →
        ∃ m1 : Mem,
          scratchEnsure A m s (len + 1) = .ok none s' m1 ∧ m' = m1 ∧
          s.ptr = none ∧ s' = s ∧ m1 = m ∧
          len + 1 ≤ scratchInlineCap ∧ inline' = cStringInlineWrite inline content) ∧
      (∀ p, slot = some p → inline' = inline ∧
        ∃ m1 : Mem,
          scratchEnsure A m s (len + 1) = .ok (some p) s' m1 ∧
          cStringHeapFinish p doc start len m1 = .ok m' ∧
          len + 1 ≤ s'.cap ∧ s'.cap ≤ maxUsize ∧
          ((s.ptr = some p ∧ s' = s ∧ m1 = m) ∨
           (s.ptr ≠ some p ∧
             match s.ptr with
             | none => ∀ id : AllocId, id ≠ p.prov.id → m1.cells id = m.cells id
             | some old => old.prov.id ≠ p.prov.id ∧ m1.cells old.prov.id = none ∧
                 ∀ id : AllocId, id ≠ old.prov.id → id ≠ p.prov.id →
                   m1.cells id = m.cells id)))) := by
  dsimp only
  unfold cStringSource
  dsimp only
  cases hscr : scratchEnsure A m s (len + 1) with
  | fail mF =>
      dsimp only
      have hmF : mF = m := scratchEnsure_fail_unchanged hscr
      refine ⟨?_, ?_, ?_⟩
      · intro f h; cases h
      · intro m' s' inline' h
        injection h with hm hs hinl
        rw [← hm, ← hs, ← hinl]
        exact ⟨hmF, rfl, rfl, by simpa [hmF] using hscr, hwf, hswf⟩
      · intro slot s' m' inline' content h; cases h
  | ok slot s1 m1 =>
      dsimp only
      obtain ⟨hwf1, hswf1, hcases⟩ := scratchEnsure_ok_spec hA hwf hswf hscr
      cases slot with
      | none =>
          dsimp only
          rcases hcases with ⟨hslotNone, hsptr, hs1eq, hm1eq, hcap⟩ | ⟨q, hqp, _⟩
          · subst s1
            subst m1
            refine ⟨?_, ?_, ?_⟩
            · intro f h; cases h
            · intro m' s' inline' h; cases h
            · intro slot' s' m' inline' content' hEq
              cases hEq
              refine ⟨rfl, ?_, ?_, hwf, hswf, rfl, ?_, ?_, ?_, ?_, ?_⟩
              · simp [cStringDocSlice]
              · exact cStringContent_getD_len m doc start len
              · intro j hj; rfl
              · unfold CStringContentAt
                dsimp only
                constructor
                · intro i hi
                  simp only [cStringBufferByte, cStringInlineWrite, if_pos hi]
                · simp only [cStringBufferByte, cStringInlineWrite]
                  have hlt : len < (cStringDocSlice m doc start len ++ [0]).length := by
                    simp [cStringDocSlice]
                  simp only [if_pos hlt, cStringContent_getD_len m doc start len]
              · intro p hp; cases hp
              · intro _
                refine ⟨m, rfl, rfl, hsptr, rfl, rfl, hcap, rfl⟩
              · intro p hp; cases hp
          · simp at hqp
      | some p =>
          dsimp only
          rcases hcases with ⟨hslotNone, _⟩ | ⟨q, hqp, hs1eq, hcapLen, hcapMax, _, hbranch⟩
          · simp at hslotNone
          · have hpq : p = q := Option.some.inj hqp
            subst q
            have hs1ptr : s1.ptr = some p := by
              rw [hs1eq]
            obtain ⟨hge0, hmax0, hpOff, hpW, hpC, hpBor, c0, hc0, hc0gen,
              hc0own, hc0ext, hc0refs, hc0bors⟩ :=
              ScratchState.WF_some hswf1 hs1ptr
            have hpCell : ∃ c : Cell, m1.cells p.prov.id = some c ∧
                c.gen = p.prov.gen ∧ len + 1 ≤ c.extent :=
              ⟨c0, hc0, hc0gen, by rw [hc0ext]; exact hcapLen⟩
            have hdocPkg : p.prov.id ≠ doc.prov.id ∧
                (∀ k, k < len → doc.Readable m1 (start + k)) ∧
                m1.cells doc.prov.id = m.cells doc.prov.id := by
              rcases hbranch with ⟨hsptr, hs1s, hm1m⟩ | ⟨hsne, hframe⟩
              · subst hs1s
                subst hm1m
                exact ⟨fun h => hnoalias p hsptr h.symm, hread, rfl⟩
              · obtain ⟨_, hmfresh⟩ : s.ptr ≠ some p ∧ m.cells p.prov.id = none := by
                  rcases scratchEnsure_ok_some_origin hA hwf hswf hscr with
                    ⟨hsptr, _, _⟩ | ⟨hsne', hmfresh⟩
                  · exact absurd hsptr hsne
                  · exact ⟨hsne', hmfresh⟩
                have hresCap : 256 ≤ s.residentCap := by
                  unfold ScratchState.residentCap
                  cases hs : s.ptr with
                  | none => simp [hs, scratchInlineCap]
                  | some old =>
                      have hw := ScratchState.WF_some hswf hs
                      simpa [ScratchState.residentCap, hs, scratchInlineCap] using hw.1
                have hnotfit : ¬ (len + 1 ≤ s.residentCap) := by
                  intro hfit
                  unfold scratchEnsure at hscr
                  rw [if_pos hfit] at hscr
                  injection hscr with hptr _ _
                  exact hsne hptr
                have hlenPos : 0 < len := by omega
                obtain ⟨cd, hcd, _⟩ := hread 0 hlenPos
                have hnotid : p.prov.id ≠ doc.prov.id := by
                  intro hEq
                  have hsome : m.cells p.prov.id = some cd := by
                    rw [hEq]; exact hcd
                  rw [hmfresh] at hsome
                  cases hsome
                have hdocCells : m1.cells doc.prov.id = m.cells doc.prov.id := by
                  cases hs : s.ptr with
                  | none =>
                      have hf := hframe
                      simp only [hs] at hf
                      exact hf doc.prov.id (by intro hEq; exact hnotid hEq.symm)
                  | some old =>
                      have hnoold : doc.prov.id ≠ old.prov.id := hnoalias old hs
                      have hf := hframe
                      simp only [hs] at hf
                      exact hf.2.2 doc.prov.id hnoold (by intro hEq; exact hnotid hEq.symm)
                exact ⟨hnotid, (fun k hk => Ptr.Readable.of_cells_eq hdocCells (hread k hk)), hdocCells⟩
            obtain ⟨hid, hdocRead1, hdocCells1⟩ := hdocPkg
            obtain ⟨m2, hfin, hwf2, hframe2, hbytes2, hnul2, hmeta2⟩ :=
              cStringHeapFinish_spec (p := p) (doc := doc) (start := start) (len := len) (m := m1)
                hwf1 hdocW hdocRead1 hpOff hpW hpC hpCell hid
            obtain ⟨c1, c2, hc1, hc2, hcgen, hcext, hcown, hcrefs, hcbors⟩ := hmeta2
            have hc1_eq_c0 : c1 = c0 := by
              rw [hc1] at hc0
              exact Option.some.inj hc0
            have hs1wf2 : s1.WF m2 := by
              unfold ScratchState.WF
              rw [hs1ptr]
              exact ⟨hge0, hmax0, hpOff, hpW, hpC, hpBor,
                ⟨c2, hc2, by rw [hcgen, hc1_eq_c0, hc0gen],
                  by rw [hcown, hc1_eq_c0, hc0own],
                  by rw [hcext, hc1_eq_c0, hc0ext],
                  by rw [hcrefs, hc1_eq_c0, hc0refs],
                  by rw [hcbors, hc1_eq_c0, hc0bors]⟩⟩
            have hdocCells2 : m2.cells doc.prov.id = m.cells doc.prov.id :=
              (hframe2 doc.prov.id (by intro hEq; exact hid hEq.symm)).trans hdocCells1
            simp only [hfin]
            refine ⟨?_, ?_, ?_⟩
            · intro f h; cases h
            · intro m' s' inline' h; cases h
            · intro slot' s' m' inline' content' hEq
              cases hEq
              refine ⟨rfl, ?_, ?_, hwf2, hs1wf2, hdocCells2, ?_, ?_, ?_, ?_, ?_⟩
              · simp [cStringDocSlice]
              · exact cStringContent_getD_len m doc start len
              · intro j hj
                exact memByte_cells_congr (p := doc) hdocCells2
              · unfold CStringContentAt
                dsimp only
                constructor
                · intro i hi
                  by_cases hilt : i < len
                  · have hdocB : memByte m1 doc (doc.offset + (start + i) * doc.width) =
                        memByte m doc (doc.offset + (start + i) * doc.width) :=
                      memByte_cells_congr (p := doc) hdocCells1
                    have hdocB2 : memByte m2 doc (doc.offset + (start + i) * doc.width) =
                        memByte m doc (doc.offset + (start + i) * doc.width) :=
                      memByte_cells_congr (p := doc) hdocCells2
                    have hbuf'' : memByte m2 p (p.offset + i * p.width) =
                        memByte m doc (doc.offset + (start + i) * doc.width) := by
                      have hb := hbytes2 i hilt
                      have hb' : memByte m2 p (p.offset + i * p.width) =
                          memByte m1 doc (doc.offset + (start + i) * doc.width) := by
                        simpa using hb
                      exact hb'.trans hdocB
                    have hget' : (cStringDocSlice m2 doc start len ++ [0]).getD i 0 =
                        memByte m doc (doc.offset + (start + i) * doc.width) :=
                      (cStringContent_getD_lt (m := m2) (doc := doc)
                        (start := start) (len := len) (i := i) hilt).trans hdocB2
                    simp only [cStringBufferByte]
                    rw [hbuf'', hget']
                  · have hlenContent :
                        (cStringDocSlice m2 doc start len ++ [0]).length = len + 1 := by
                      simp [cStringDocSlice]
                    have hieq : i = len := by omega
                    simp only [cStringBufferByte]
                    rw [hieq, hnul2, cStringContent_getD_len m2 doc start len]
                · simp only [cStringBufferByte]
                  exact hnul2
              · intro p' hp'
                have hpp : p = p' := Option.some.inj hp'
                subst p'
                refine ⟨hpOff, hpW, hpC, hpBor, ?_⟩
                refine ⟨c2, hc2, ?_, ?_, ?_, ?_, ?_⟩
                · rw [hcgen, hc1_eq_c0, hc0gen]
                · rw [hcown, hc1_eq_c0, hc0own]
                · rw [hcext, hc1_eq_c0, hc0ext]
                · rw [hcrefs, hc1_eq_c0, hc0refs]
                · rw [hcbors, hc1_eq_c0, hc0bors]
              · intro hp; cases hp
              · intro p' hp'
                have hpp : p = p' := Option.some.inj hp'
                subst p'
                refine ⟨rfl, m1, rfl, hfin, hcapLen, hcapMax, hbranch⟩

/-! ## `newBigInt` model -/

/-- The CPython-call part of `newBigInt`; the returned integer is the
abstract result of `longFromString`, not tied here to the lexeme bytes. -/
def LongFromStringCall (E : Env) (s : Invocation) (slot : Option Ptr)
    (res : Except Fail ObjId) (t : Invocation) : Prop :=
  let args := [.num (cStringPtrScalar slot), .num 0, .num 10]
  (longFromString E).pre s args ∧
  ((∃ out o n, (longFromString E).postOk s args (.newRef o) out t ∧
      n.wellFormed ∧ t = s.alloc o (.int n) ∧ res = .ok o) ∨
   (∃ out e, (longFromString E).postErr s args .null out e t ∧
      e = ⟨.value, "digit limit", none, none⟩ ∧ t = s.raise e ∧
      res = .error .pyError))

def NewBigIntDenotes (E : Env) (A : AllocOp) (s t : Invocation) (m m' : Mem)
    (scr scr' : ScratchState) (inline inline' : Nat → UInt8) (doc : Ptr) (start len : Nat)
    (res : Except Fail ObjId) : Prop :=
  (∃ mF sF inlineF,
    cStringSource A m scr inline doc start len = .fail mF sF inlineF ∧
    res = .error .noMemory ∧ m' = mF ∧ scr' = sF ∧ inline' = inlineF ∧ t = s) ∨
  ∃ slot scr1 m1 inline1 content,
    cStringSource A m scr inline doc start len = .ok slot scr1 m1 inline1 content ∧
    content = cStringDocSlice m doc start len ++ [0] ∧
    CStringContentAt m1 inline1 slot doc start len ∧
    LongFromStringCall E s slot res t ∧ scr' = scr1 ∧ m' = m1 ∧ inline' = inline1

theorem newBigInt_contract {S : Singletons} {E : Env} {A : AllocOp} (hA : A.Admissible)
    {s t : Invocation} {m m' : Mem} {scr scr' : ScratchState}
    {inline inline' : Nat → UInt8} {doc : Ptr} {start len : Nat}
    {res : Except Fail ObjId}
    (hwf : m.WF) (hswf : scr.WF m) (hdocW : doc.width = 1)
    (hread : ∀ k, k < len → doc.Readable m (start + k))
    (hnoalias : ∀ p, scr.ptr = some p → doc.prov.id ≠ p.prov.id)
    (hlen : len + 1 ≤ maxUsize) (hs : Invocation.MultiSafe S s)
    (hden : NewBigIntDenotes E A s t m m' scr scr' inline inline' doc start len res) :
    Invocation.MultiSafe S t ∧
      ((res = .error .noMemory ∧ m' = m ∧ scr' = scr ∧ inline' = inline ∧ t = s ∧
          m'.WF ∧ scr'.WF m') ∨
       (∃ o n slot, res = .ok o ∧ n.wellFormed ∧ t = s.alloc o (.int n) ∧
          t.owned = o :: s.owned ∧ CStringContentAt m' inline' slot doc start len ∧
          m'.WF ∧ scr'.WF m') ∨
       (∃ e slot, res = .error .pyError ∧ e = ⟨.value, "digit limit", none, none⟩ ∧
          t = s.raise e ∧ CStringContentAt m' inline' slot doc start len ∧
          m'.WF ∧ scr'.WF m')) := by
  have hc := cStringSource_contract (A := A) (inline := inline) hA hwf hswf hdocW hread hnoalias hlen
  dsimp only at hc
  rcases hc with ⟨hnofault, hfail, hok⟩
  unfold NewBigIntDenotes at hden
  rcases hden with ⟨mF, sF, inlineF, hscrFail, hres, hFm', hFs', hFinl', hFt⟩ |
    ⟨slot, scr1, m1, inline1, content, hscrOk, hcontent, hcontentAt, hlong, hscr', hm', hinline'⟩
  · obtain ⟨hmF, hsF, hinlF, hscrFailM, hwfF, hswfF⟩ := hfail mF sF inlineF hscrFail
    refine ⟨?_, Or.inl ?_⟩
    · rw [hFt]; exact hs
    · refine ⟨hres, ?_, ?_, ?_, hFt, ?_, ?_⟩
      · exact hFm'.trans hmF
      · exact hFs'.trans hsF
      · exact hFinl'.trans hinlF
      · rw [hFm', hmF]; exact hwfF
      · rw [hFs', hsF, hFm', hmF]; exact hswfF
  · obtain ⟨hcontEq, hcontLen, hcontNul, hm1wf, hscr1wf, hdocCells, hdocBytes,
      hcontentAt', hslotInfo, hinlineInfo, hheapInfo⟩ :=
      hok slot scr1 m1 inline1 content hscrOk
    subst m'
    subst scr'
    subst inline'
    unfold LongFromStringCall at hlong
    dsimp only at hlong
    rcases hlong with ⟨hpre, hpost⟩
    rcases hpost with hokLong | herrLong
    · obtain ⟨out, o, n, hpostOk, hnwf, ht, hres⟩ := hokLong
      unfold longFromString at hpostOk
      rcases hpostOk with ⟨o', n', hr', hn', hfHeap, hfOwned, hfBor, ht'⟩
      have hoo : o = o' := by injection hr'
      have hfHeap' : o ∉ s.heap.objects := by rw [hoo]; exact hfHeap
      have hfOwned' : o ∉ s.owned := by rw [hoo]; exact hfOwned
      have hfBor' : o ∉ s.borrowed := by rw [hoo]; exact hfBor
      have hpostAlloc : AllocPost s (.int n) (.newRef o) t :=
        ⟨o, rfl, hfHeap', hfOwned', hfBor', ht⟩
      obtain ⟨hms, o0, hr0, hcell0, hown0⟩ :=
        allocPost_multiSafe_shape hs hpostAlloc hnwf rfl rfl
          (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      have ho0 : o = o0 := by injection hr0
      have hown : t.owned = o :: s.owned := by
        rw [ho0]; exact hown0
      refine ⟨hms, Or.inr (Or.inl ?_)⟩
      refine ⟨o, n, slot, hres, hnwf, ht, hown, hcontentAt, hm1wf, hscr1wf⟩
    · obtain ⟨out, e, hpostErr, he, ht, hres⟩ := herrLong
      have hms : Invocation.MultiSafe S t :=
        (raise_multiSafe_error_contract (cls := .value) (name := "digit limit")
          hs (r := .null) rfl he ht).1
      refine ⟨hms, Or.inr (Or.inr ?_)⟩
      refine ⟨e, slot, hres, he, ht, hcontentAt, hm1wf, hscr1wf⟩

/-! ## `newFloatLexeme` model -/

def floatBitsInt (f : Float) : Int := ((Float.toBits f).toNat : Int)

theorem floatBitsInt_range (f : Float) :
    0 ≤ floatBitsInt f ∧ floatBitsInt f < 2 ^ 64 := by
  unfold floatBitsInt
  have hlt := (Float.toBits f).toNat_lt
  constructor
  · exact Int.natCast_nonneg _
  · exact_mod_cast hlt

theorem float_ofBits_floatBitsInt (f : Float) :
    Float.ofBits (UInt64.ofNat (floatBitsInt f).toNat) = f := by
  unfold floatBitsInt
  simp only [Int.toNat_natCast, UInt64.ofNat_toNat]
  rcases f with ⟨m⟩
  show Float.ofModel (Float.Model.ofBits m.toBits) = Float.ofModel m
  congr 1
  show Float.Model.ofBits m.toBits = m
  unfold Float.Model.ofBits
  change Float.Model.pack m.unpack = m
  exact Zjson.Python.FloatGlue.model_pack_unpack m

/-- The CPython-call part of `newFloatLexeme`; the returned double is the
abstract result of `stringToDouble`, not tied here to the lexeme bytes. -/
def FloatLexemeCallDenotes (E : Env) (s : Invocation) (slot : Option Ptr)
    (res : Except Fail ObjId) (t : Invocation) : Prop :=
  let args := [.num (cStringPtrScalar slot), .num 0, .obj none]
  (stringToDouble E).pre s args ∧
  ((∃ f tD out x, (stringToDouble E).postOk s args (.fp f) out tD ∧
      (errOccurred E).postOk tD [] (.borrow x) [] t ∧ t = tD ∧ res = .error .pyError) ∨
   (∃ out eD tD x, (stringToDouble E).postErr s args (.fp 0) out eD tD ∧
      eD = ⟨.value, "invalid", none, none⟩ ∧
      (errOccurred E).postOk tD [] (.borrow x) [] t ∧ t = tD ∧ res = .error .pyError) ∨
   (∃ f tD out, (stringToDouble E).postOk s args (.fp f) out tD ∧
      (errOccurred E).postOk tD [] .null [] tD ∧
      (floatFromDouble E).pre tD [.num (floatBitsInt f)] ∧
      ((∃ outF o, (floatFromDouble E).postOk tD [.num (floatBitsInt f)]
          (.newRef o) outF t ∧ res = .ok o) ∨
       (∃ outF eF, (floatFromDouble E).postErr tD [.num (floatBitsInt f)]
          .null outF eF t ∧
          eF = ⟨.memory, "float", none, none⟩ ∧ t = tD.raise eF ∧
          res = .error .pyError))))

def NewFloatLexemeDenotes (E : Env) (A : AllocOp) (s t : Invocation) (m m' : Mem)
    (scr scr' : ScratchState) (inline inline' : Nat → UInt8) (doc : Ptr) (start len : Nat)
    (res : Except Fail ObjId) : Prop :=
  (∃ mF sF inlineF,
    cStringSource A m scr inline doc start len = .fail mF sF inlineF ∧
    res = .error .noMemory ∧ m' = mF ∧ scr' = sF ∧ inline' = inlineF ∧ t = s) ∨
  ∃ slot scr1 m1 inline1 content,
    cStringSource A m scr inline doc start len = .ok slot scr1 m1 inline1 content ∧
    content = cStringDocSlice m doc start len ++ [0] ∧
    CStringContentAt m1 inline1 slot doc start len ∧
    scr' = scr1 ∧ m' = m1 ∧ inline' = inline1 ∧ FloatLexemeCallDenotes E s slot res t

theorem newFloatLexeme_contract {S : Singletons} {E : Env} {A : AllocOp} (hA : A.Admissible)
    {s t : Invocation} {m m' : Mem} {scr scr' : ScratchState}
    {inline inline' : Nat → UInt8} {doc : Ptr} {start len : Nat}
    {res : Except Fail ObjId}
    (hwf : m.WF) (hswf : scr.WF m) (hdocW : doc.width = 1)
    (hread : ∀ k, k < len → doc.Readable m (start + k))
    (hnoalias : ∀ p, scr.ptr = some p → doc.prov.id ≠ p.prov.id)
    (hlen : len + 1 ≤ maxUsize) (hs : Invocation.MultiSafe S s)
    (hden : NewFloatLexemeDenotes E A s t m m' scr scr' inline inline' doc start len res) :
    Invocation.MultiSafe S t ∧ m'.WF ∧ scr'.WF m' ∧
      ((res = .error .noMemory ∧ m' = m ∧ scr' = scr ∧ inline' = inline ∧ t = s) ∨
       (∃ slot, CStringContentAt m' inline' slot doc start len ∧
          ((res = .error .pyError ∧ t.owned = s.owned ∧
              ((∃ e, t = s.raise e ∧ e = ⟨.value, "invalid", none, none⟩) ∨
               (∃ eD, s.err = some eD ∧ t = s) ∨
               (∃ eF, t = s.raise eF ∧ eF = ⟨.memory, "float", none, none⟩))) ∨
           (∃ o f, res = .ok o ∧ t = s.alloc o (.float f) ∧
             t.owned = o :: s.owned)))) := by
  have hc := cStringSource_contract (A := A) (inline := inline) hA hwf hswf hdocW hread hnoalias hlen
  dsimp only at hc
  rcases hc with ⟨hnofault, hfail, hok⟩
  unfold NewFloatLexemeDenotes at hden
  rcases hden with ⟨mF, sF, inlineF, hscrFail, hres, hFm', hFs', hFinl', hFt⟩ |
    ⟨slot, scr1, m1, inline1, content, hscrOk, hcontent, hcontentAt, hscr', hm', hinline', hcall⟩
  · obtain ⟨hmF, hsF, hinlF, hscrFailM, hwfF, hswfF⟩ := hfail mF sF inlineF hscrFail
    refine ⟨?_, ?_, ?_, Or.inl ?_⟩
    · rw [hFt]; exact hs
    · rw [hFm', hmF]; exact hwfF
    · rw [hFs', hsF, hFm', hmF]; exact hswfF
    · refine ⟨hres, ?_, ?_, ?_, hFt⟩
      · exact hFm'.trans hmF
      · exact hFs'.trans hsF
      · exact hFinl'.trans hinlF
  · obtain ⟨hcontEq, hcontLen, hcontNul, hm1wf, hscr1wf, hdocCells, hdocBytes,
      hcontentAt', hslotInfo, hinlineInfo, hheapInfo⟩ :=
      hok slot scr1 m1 inline1 content hscrOk
    subst m'
    subst scr'
    subst inline'
    unfold FloatLexemeCallDenotes at hcall
    dsimp only at hcall
    rcases hcall with ⟨hpre, hpost⟩
    rcases hpost with h1 | hpost'
    · obtain ⟨f, tD, out, x, hstd, herr, htD, hres⟩ := h1
      unfold stringToDouble at hstd
      obtain ⟨f', hfp, htDs⟩ := hstd
      unfold errOccurred at herr
      rcases herr with ⟨hts, herrCases⟩
      rcases herrCases with ⟨herrNone, hborNull⟩ | ⟨e, herrSome, x', hborEq⟩
      · cases hborNull
      · have htS : t = s := hts.trans htDs
        have herrSomeS : s.err = some e := by
          rw [← htDs]; exact herrSome
        have hms : Invocation.MultiSafe S t := by rw [htS]; exact hs
        refine ⟨hms, hm1wf, hscr1wf, Or.inr ⟨slot, hcontentAt, Or.inl ⟨hres, ?_, ?_⟩⟩⟩
        · rw [htS]
        · refine Or.inr (Or.inl ?_)
          exact ⟨e, herrSomeS, htS⟩
    · rcases hpost' with h2 | h3
      · obtain ⟨out, eD, tD, x, hstd, heD, herr, htD, hres⟩ := h2
        unfold stringToDouble at hstd
        rcases hstd with ⟨_, _, hstdCases⟩
        rcases hstdCases with ⟨_, _, htDraise⟩ | ⟨o, hsome, _⟩
        · have htEq : t = s.raise eD := by
            rw [htD, htDraise, heD]
          have hms : Invocation.MultiSafe S t := by
            rw [htEq]
            apply Invocation.raise_multiSafe hs
            intro o ho
            rw [heD] at ho
            simp at ho
          refine ⟨hms, hm1wf, hscr1wf, Or.inr ⟨slot, hcontentAt, Or.inl ⟨hres, ?_, ?_⟩⟩⟩
          · rw [htEq]; rfl
          · refine Or.inl ?_
            exact ⟨eD, htEq, heD⟩
        · cases hsome
      · obtain ⟨f, tD, out, hstd, herrNull, hpreF, hff⟩ := h3
        unfold stringToDouble at hstd
        obtain ⟨f', hfp, htDs⟩ := hstd
        subst tD
        rcases hff with ⟨outF, o, hpostF, hres⟩ | ⟨outF, eF, hpostF, heF, htF, hres⟩
        · unfold floatFromDouble at hpostF
          obtain ⟨hpostAlloc, _⟩ := hpostF
          rw [float_ofBits_floatBitsInt f] at hpostAlloc
          rcases hpostAlloc with ⟨o', hr', hf1, hf2, hf3, htAlloc⟩
          have hor : o = o' := by injection hr'
          have hf1' : o ∉ s.heap.objects := by rw [hor]; exact hf1
          have hf2' : o ∉ s.owned := by rw [hor]; exact hf2
          have hf3' : o ∉ s.borrowed := by rw [hor]; exact hf3
          have htAlloc' : t = s.alloc o (.float f) := by
            rw [hor]; exact htAlloc
          have hpostAlloc' : AllocPost s (.float f) (.newRef o) t :=
            ⟨o, rfl, hf1', hf2', hf3', htAlloc'⟩
          have hms : Invocation.MultiSafe S t :=
            allocPost_multiSafe hs hpostAlloc' rfl rfl rfl
              (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          refine ⟨hms, hm1wf, hscr1wf, Or.inr ⟨slot, hcontentAt, Or.inr ?_⟩⟩
          refine ⟨o, f, hres, htAlloc', ?_⟩
          rw [htAlloc']; rfl
        · have htEq : t = s.raise eF := htF
          have hms : Invocation.MultiSafe S t := by
            rw [htEq]
            apply Invocation.raise_multiSafe hs
            intro o ho
            rw [heF] at ho
            simp at ho
          refine ⟨hms, hm1wf, hscr1wf, Or.inr ⟨slot, hcontentAt, Or.inl ⟨hres, ?_, ?_⟩⟩⟩
          · rw [htEq]; rfl
          · refine Or.inr (Or.inr ?_)
            exact ⟨eF, htEq, heF⟩

/-! ## Non-vacuity witnesses -/

private def lexemeDocCell : Cell :=
  { gen := 0, extent := 8,
    bytes := fun i =>
      if i = 0 then 0x31 else if i = 1 then 0x32 else if i = 2 then 0x33 else 0,
    init := fun i => decide (i < 8), refs := 0, borrows := 0, owner := .cpython }

private def lexemeLongDocCell : Cell :=
  { gen := 0, extent := 304, bytes := fun _ => 0,
    init := fun i => decide (i < 304), refs := 0, borrows := 0, owner := .cpython }

private def lexemeDocPtr : Ptr := ⟨⟨7, 0⟩, 0, 1, true, false⟩

private def singleCellMem (id : AllocId) (c : Cell) : Mem :=
  { cells := fun j => if j = id then some c else none
    gens := fun _ => 0, nextId := id + 1, freeList := [] }

private def lexemeDocMem : Mem := singleCellMem 7 lexemeDocCell
private def lexemeLongDocMem : Mem := singleCellMem 7 lexemeLongDocCell

private theorem singleCellMem_WF (id : AllocId) (c : Cell) (hgen : c.gen = 0) :
    (singleCellMem id c).WF := by
  refine ⟨by simp [singleCellMem], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; simp [singleCellMem] at hj
  · intro j c' hc
    unfold singleCellMem at hc ⊢
    by_cases hji : j = id
    · rw [hji] at hc ⊢
      simp only [if_true] at hc ⊢
      rw [Option.some.injEq] at hc
      subst hc
      rw [hgen]
    · simp [hji] at hc
  · intro j hj; simp [singleCellMem] at hj
  · intro j hc
    change j < id + 1
    by_cases hji : j = id
    · rw [hji]; exact Nat.lt_succ_self id
    · unfold singleCellMem at hc; simp [hji] at hc
  · intro j hj
    have hid : (singleCellMem id c).nextId = id + 1 := rfl
    rw [hid] at hj
    unfold singleCellMem
    by_cases hji : j = id
    · subst j; omega
    · simp [hji]

private theorem lexemeLongDocMem_WF : lexemeLongDocMem.WF :=
  singleCellMem_WF 7 lexemeLongDocCell rfl

private theorem lexemeLongDocMem_readable_of_lt {len : Nat} (hlen : len ≤ 304) :
    ∀ k, k < len → lexemeDocPtr.Readable lexemeLongDocMem (0 + k) := by
  intro k hk
  refine ⟨lexemeLongDocCell, ?_, rfl, ?_, ?_⟩
  · simp [lexemeLongDocMem, singleCellMem, lexemeDocPtr]
  · simp [lexemeDocPtr, lexemeLongDocCell]; omega
  · intro j hj
    simp [lexemeDocPtr] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [lexemeDocPtr, lexemeLongDocCell, Nat.mul_one, Nat.add_zero]
    exact decide_eq_true (by omega : 0 + (0 + k) < 304)

private theorem lexemeDocSlice :
    cStringDocSlice lexemeDocMem lexemeDocPtr 0 3 = ([0x31, 0x32, 0x33] : List UInt8) := by
  decide

private theorem scratchEmpty_WF (m : Mem) : ScratchState.empty.WF m := by
  unfold ScratchState.WF ScratchState.empty
  rfl

private def lexemeScratchPtr : Ptr := ⟨⟨8, 0⟩, 0, 1, false, false⟩

private def lexemeScratchCell : Cell :=
  { gen := 0, extent := 512, bytes := fun _ => 0, init := fun _ => true,
    refs := 0, borrows := 0, owner := .zig }

private def lexemeReuseMem : Mem :=
  { cells := fun j =>
      if j = 7 then some lexemeDocCell
      else if j = 8 then some lexemeScratchCell else none
    gens := fun _ => 0, nextId := 9, freeList := [] }

private def lexemeReuseScratch : ScratchState := ⟨some lexemeScratchPtr, 512⟩

private theorem lexemeReuseMem_WF : lexemeReuseMem.WF := by
  refine ⟨by simp [lexemeReuseMem], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; simp [lexemeReuseMem] at hj
  · intro j c hc
    unfold lexemeReuseMem at hc ⊢
    by_cases h7 : j = 7
    · subst j
      have hc' : some lexemeDocCell = some c := by simpa [lexemeReuseMem] using hc
      have hce : lexemeDocCell = c := Option.some.inj hc'
      subst hce
      rfl
    · by_cases h8 : j = 8
      · subst j
        have hc' : some lexemeScratchCell = some c := by
          simpa [lexemeReuseMem, show (8 : Nat) ≠ 7 by decide] using hc
        have hce : lexemeScratchCell = c := Option.some.inj hc'
        subst hce
        rfl
      · simp [h7, h8] at hc
  · intro j hj; simp [lexemeReuseMem] at hj
  · intro j hc
    change j < 9
    by_cases h7 : j = 7
    · subst j; decide
    · by_cases h8 : j = 8
      · subst j; decide
      · unfold lexemeReuseMem at hc; simp [h7, h8] at hc
  · intro j hj
    change 9 ≤ j at hj
    have h7 : j ≠ 7 := by omega
    have h8 : j ≠ 8 := by omega
    unfold lexemeReuseMem; simp [h7, h8]

private theorem lexemeReuseScratch_WF : lexemeReuseScratch.WF lexemeReuseMem := by
  unfold lexemeReuseScratch ScratchState.WF
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨lexemeScratchCell, by simp [lexemeReuseMem, lexemeScratchPtr], rfl, rfl, rfl, rfl, rfl⟩

private theorem lexemeReuseDocMem_readable :
    ∀ k, k < 3 → lexemeDocPtr.Readable lexemeReuseMem (0 + k) := by
  intro k hk
  refine ⟨lexemeDocCell, ?_, rfl, ?_, ?_⟩
  · simp [lexemeReuseMem, lexemeDocPtr]
  · simp [lexemeDocPtr, lexemeDocCell]; omega
  · intro j hj
    simp [lexemeDocPtr] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [lexemeDocPtr, lexemeDocCell, Nat.mul_one, Nat.add_zero]
    exact decide_eq_true (by omega : 0 + (0 + k) < 8)

private def lexemeNoAlloc : AllocOp := { alloc := fun _ _ => none }

private theorem lexemeNoAlloc_admissible : lexemeNoAlloc.Admissible := by
  intro m n p m' hwf h
  simp [lexemeNoAlloc] at h

private theorem cStringContentAt_inline_self (m : Mem) (inline : Nat → UInt8)
    (doc : Ptr) (start len : Nat) :
    CStringContentAt m (cStringInlineWrite inline (cStringDocSlice m doc start len ++ [0]))
      none doc start len := by
  unfold CStringContentAt
  constructor
  · intro i hi
    simp only [cStringBufferByte, cStringInlineWrite]
    rw [if_pos hi]
  · simp only [cStringBufferByte, cStringInlineWrite]
    have hlenlt : len < (cStringDocSlice m doc start len ++ [0]).length := by
      simp [cStringDocSlice]
    rw [if_pos hlenlt]
    exact cStringContent_getD_len m doc start len

private theorem cStringContentAt_len_zero (m : Mem) (inline : Nat → UInt8) (doc : Ptr) :
    CStringContentAt m (cStringInlineWrite inline ([0] : List UInt8)) none doc 0 0 := by
  simpa [cStringDocSlice] using cStringContentAt_inline_self m inline doc 0 0

private theorem cStringSource_len_zero (A : AllocOp) (m : Mem) (inline : Nat → UInt8)
    (doc : Ptr) :
    cStringSource A m ScratchState.empty inline doc 0 0 =
      .ok none ScratchState.empty m (cStringInlineWrite inline ([0] : List UInt8)) [0] := by
  unfold cStringSource
  have hscr : scratchEnsure A m ScratchState.empty 1 = .ok none ScratchState.empty m := by
    unfold scratchEnsure
    have hfit : (1 : Nat) ≤ ScratchState.residentCap ScratchState.empty := by
      simp [ScratchState.residentCap, ScratchState.empty, scratchInlineCap]
    rw [if_pos hfit]
    rfl
  rw [hscr]
  simp [cStringDocSlice]

private def lexemeInline : Nat → UInt8 := fun _ => 0xAA
private def lexemeInlineZero : Nat → UInt8 :=
  cStringInlineWrite lexemeInline ([0] : List UInt8)

private theorem sampleInvocation_safe_local :
    Invocation.Safe sampleSingletons sampleInvocation := by decide

private theorem sampleInvocation_safe_noerr_local :
    Invocation.Safe sampleSingletons { sampleInvocation with err := none } := by decide

private theorem sampleInvocation_multiSafe_local :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  sampleInvocation_safe_local.toMultiSafe

private theorem sampleInvocation_multiSafe_noerr_local :
    Invocation.MultiSafe sampleSingletons { sampleInvocation with err := none } :=
  sampleInvocation_safe_noerr_local.toMultiSafe

private theorem longFromString_pre_none (E : Env) (s : Invocation) :
    (longFromString E).pre s [.num (cStringPtrScalar none), .num 0, .num 10] := by
  unfold longFromString
  dsimp only
  show (0 : Int) < 1 ∧ (10 : Int) = 10
  decide

private theorem longFromString_postOk_none (E : Env) (s : Invocation) (n : PyLong)
    (hnwf : n.wellFormed)
    (hheap : 9 ∉ s.heap.objects) (howned : 9 ∉ s.owned) (hborrowed : 9 ∉ s.borrowed) :
    (longFromString E).postOk s [.num (cStringPtrScalar none), .num 0, .num 10]
      (.newRef 9) [] (s.alloc 9 (.int n)) := by
  unfold longFromString
  dsimp only
  exact ⟨9, n, rfl, hnwf, hheap, howned, hborrowed, rfl⟩

private theorem longFromString_postErr_none (E : Env) (s : Invocation) :
    (longFromString E).postErr s [.num (cStringPtrScalar none), .num 0, .num 10]
      .null [] ⟨.value, "digit limit", none, none⟩
      (s.raise ⟨.value, "digit limit", none, none⟩) := by
  unfold longFromString
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem stringToDouble_pre_none (E : Env) (s : Invocation) :
    (stringToDouble E).pre s [.num (cStringPtrScalar none), .num 0, .obj none] := by
  unfold stringToDouble
  dsimp only
  show (0 : Int) < 1
  decide

private theorem stringToDouble_postOk_fp0 (E : Env) (s : Invocation) :
    (stringToDouble E).postOk s [.num (cStringPtrScalar none), .num 0, .obj none]
      (.fp 0) [] s := by
  unfold stringToDouble
  dsimp only
  exact ⟨0, rfl, rfl⟩

private theorem stringToDouble_postErr_invalid (E : Env) (s : Invocation) :
    (stringToDouble E).postErr s [.num (cStringPtrScalar none), .num 0, .obj none]
      (.fp 0) [] ⟨.value, "invalid", none, none⟩
      (s.raise ⟨.value, "invalid", none, none⟩) := by
  unfold stringToDouble
  dsimp only
  exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩

private theorem errOccurred_postOk_null (E : Env) (s : Invocation) (hs : s.err = none) :
    (errOccurred E).postOk s [] .null [] s := by
  unfold errOccurred
  dsimp only
  exact ⟨rfl, Or.inl ⟨hs, rfl⟩⟩

private theorem errOccurred_postOk_borrow (E : Env) (s : Invocation)
    (e : PyErr) (x : ObjId) (hs : s.err = some e) :
    (errOccurred E).postOk s [] (.borrow x) [] s := by
  unfold errOccurred
  dsimp only
  exact ⟨rfl, Or.inr ⟨e, hs, x, rfl⟩⟩

private theorem floatFromDouble_pre_zero (E : Env) (s : Invocation) :
    (floatFromDouble E).pre s [.num (floatBitsInt 0)] := by
  unfold floatFromDouble
  dsimp only
  exact floatBitsInt_range (0 : Float)

private theorem floatFromDouble_postOk_zero (E : Env) (s : Invocation)
    (hheap : 9 ∉ s.heap.objects) (howned : 9 ∉ s.owned) (hborrowed : 9 ∉ s.borrowed) :
    (floatFromDouble E).postOk s [.num (floatBitsInt 0)]
      (.newRef 9) [] (s.alloc 9 (.float (Float.ofBits 0))) := by
  unfold floatFromDouble
  dsimp only
  have hbits : floatBitsInt (0 : Float) = 0 := by decide
  rw [hbits]
  refine ⟨?_, rfl⟩
  exact ⟨9, rfl, hheap, howned, hborrowed, rfl⟩

private theorem floatFromDouble_postErr_float (E : Env) (s : Invocation) :
    (floatFromDouble E).postErr s [.num (floatBitsInt 0)] .null []
      ⟨.memory, "float", none, none⟩
      (s.raise ⟨.memory, "float", none, none⟩) := by
  unfold floatFromDouble
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### 1. `cString` inline copy -/

theorem witness_cString_inline :
    cStringSource m1Alloc lexemeDocMem ScratchState.empty lexemeInline
        lexemeDocPtr 0 3 =
      .ok none ScratchState.empty lexemeDocMem
        (cStringInlineWrite lexemeInline ([0x31, 0x32, 0x33] ++ [0]))
        ([0x31, 0x32, 0x33] ++ [0]) ∧
    CStringContentAt lexemeDocMem
        (cStringInlineWrite lexemeInline ([0x31, 0x32, 0x33] ++ [0]))
        none lexemeDocPtr 0 3 ∧
    cStringInlineWrite lexemeInline ([0x31, 0x32, 0x33] ++ [0]) 0 = 0x31 ∧
    cStringInlineWrite lexemeInline ([0x31, 0x32, 0x33] ++ [0]) 1 = 0x32 ∧
    cStringInlineWrite lexemeInline ([0x31, 0x32, 0x33] ++ [0]) 2 = 0x33 ∧
    cStringInlineWrite lexemeInline ([0x31, 0x32, 0x33] ++ [0]) 3 = 0 := by
  have hscr : scratchEnsure m1Alloc lexemeDocMem ScratchState.empty 4 =
      .ok none ScratchState.empty lexemeDocMem := by
    unfold scratchEnsure
    have hfit : (4 : Nat) ≤ ScratchState.residentCap ScratchState.empty := by
      simp [ScratchState.residentCap, ScratchState.empty, scratchInlineCap]
    rw [if_pos hfit]
    rfl
  have hsrc : cStringSource m1Alloc lexemeDocMem ScratchState.empty lexemeInline
      lexemeDocPtr 0 3 =
      .ok none ScratchState.empty lexemeDocMem
        (cStringInlineWrite lexemeInline (cStringDocSlice lexemeDocMem lexemeDocPtr 0 3 ++ [0]))
        (cStringDocSlice lexemeDocMem lexemeDocPtr 0 3 ++ [0]) := by
    unfold cStringSource
    rw [hscr]
  rw [lexemeDocSlice] at hsrc
  refine ⟨hsrc, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [lexemeDocSlice] using
      cStringContentAt_inline_self lexemeDocMem lexemeInline lexemeDocPtr 0 3
  · simp [cStringInlineWrite]
  · simp [cStringInlineWrite]
  · simp [cStringInlineWrite]
  · simp [cStringInlineWrite]

/-! ### 2. `cString` heap scratch reuse -/

theorem witness_cString_heap_reuse :
    ∃ m' : Mem,
      cStringSource m1Alloc lexemeReuseMem lexemeReuseScratch lexemeInline
          lexemeDocPtr 0 3 =
        .ok (some lexemeScratchPtr) lexemeReuseScratch m' lexemeInline
          (cStringDocSlice lexemeReuseMem lexemeDocPtr 0 3 ++ [0]) ∧
      m'.cells lexemeDocPtr.prov.id = lexemeReuseMem.cells lexemeDocPtr.prov.id ∧
      CStringContentAt m' lexemeInline (some lexemeScratchPtr) lexemeDocPtr 0 3 ∧
      memByte m' lexemeScratchPtr
          (lexemeScratchPtr.offset + 3 * lexemeScratchPtr.width) = 0 ∧
      (∃ c : Cell, m'.cells lexemeScratchPtr.prov.id = some c ∧
        c.gen = lexemeScratchPtr.prov.gen ∧ c.owner = .zig ∧ c.extent = 512 ∧
        c.refs = 0 ∧ c.borrows = 0) := by
  have hscr : scratchEnsure m1Alloc lexemeReuseMem lexemeReuseScratch 4 =
      .ok (some lexemeScratchPtr) lexemeReuseScratch lexemeReuseMem := by
    unfold scratchEnsure
    have hfit : (4 : Nat) ≤ ScratchState.residentCap lexemeReuseScratch := by
      simp [ScratchState.residentCap, lexemeReuseScratch]
    rw [if_pos hfit]
    rfl
  obtain ⟨m', hfin, _, hframe, _, _, _⟩ :=
    cStringHeapFinish_spec (p := lexemeScratchPtr) (doc := lexemeDocPtr)
      (start := 0) (len := 3) (m := lexemeReuseMem)
      lexemeReuseMem_WF rfl lexemeReuseDocMem_readable rfl rfl rfl
      ⟨lexemeScratchCell, by simp [lexemeReuseMem, lexemeScratchPtr], rfl, by decide⟩ (by decide)
  have hsrc : cStringSource m1Alloc lexemeReuseMem lexemeReuseScratch lexemeInline
      lexemeDocPtr 0 3 =
      .ok (some lexemeScratchPtr) lexemeReuseScratch m' lexemeInline
        (cStringDocSlice lexemeReuseMem lexemeDocPtr 0 3 ++ [0]) := by
    unfold cStringSource
    rw [hscr]
    simp only
    rw [hfin]
  have hc := cStringSource_contract (A := m1Alloc) (inline := lexemeInline)
    (m := lexemeReuseMem) (s := lexemeReuseScratch)
    (doc := lexemeDocPtr) (start := 0) (len := 3)
    m1Alloc_admissible lexemeReuseMem_WF lexemeReuseScratch_WF rfl
    lexemeReuseDocMem_readable
    (by
      intro p hp
      have hp' : lexemeScratchPtr = p := by
        simpa [lexemeReuseScratch] using hp
      subst hp'
      decide)
    (by decide)
  dsimp only at hc
  rcases hc with ⟨_, _, hok⟩
  obtain ⟨_, _, _, _, _, hdocCells, _, hCA, hslot, _, _⟩ :=
    hok (some lexemeScratchPtr) lexemeReuseScratch m' lexemeInline _ hsrc
  have hp := hslot lexemeScratchPtr rfl
  refine ⟨m', hsrc, ?_, ?_, ?_, ?_⟩
  · exact hdocCells
  · exact hCA
  · have hnul := hCA.2
    simpa [cStringBufferByte] using hnul
  · refine ⟨Classical.choose hp.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Classical.choose_spec hp.2.2.2.2 |>.1
    · exact Classical.choose_spec hp.2.2.2.2 |>.2.1
    · exact Classical.choose_spec hp.2.2.2.2 |>.2.2.1
    · exact Classical.choose_spec hp.2.2.2.2 |>.2.2.2.1
    · exact Classical.choose_spec hp.2.2.2.2 |>.2.2.2.2.1
    · exact Classical.choose_spec hp.2.2.2.2 |>.2.2.2.2.2

/-! ### 3. `cString` heap growth -/

private def lexemeGrowAlloc : Ptr × Mem := lexemeLongDocMem.alloc 512 .zig
private def lexemeGrowPtr : Ptr := lexemeGrowAlloc.1
private def lexemeGrowMem : Mem := lexemeGrowAlloc.2

private theorem lexemeGrowAlloc_id : lexemeGrowPtr.prov.id = 8 := by
  simp [lexemeGrowPtr, lexemeGrowAlloc, lexemeLongDocMem, singleCellMem, Mem.alloc]

private theorem lexemeGrowMem_WF : lexemeGrowMem.WF := by
  unfold lexemeGrowMem lexemeGrowAlloc
  exact Mem.alloc_wf lexemeLongDocMem_WF 512 .zig

private theorem lexemeGrowMem_docCells :
    lexemeGrowMem.cells lexemeDocPtr.prov.id = lexemeLongDocMem.cells lexemeDocPtr.prov.id := by
  unfold lexemeGrowMem lexemeGrowAlloc
  have hne : lexemeDocPtr.prov.id ≠ (lexemeLongDocMem.alloc 512 .zig).1.prov.id := by
    have hid : (lexemeLongDocMem.alloc 512 .zig).1.prov.id = 8 :=
      lexemeGrowAlloc_id
    rw [hid]
    decide
  exact Mem.alloc_cells_other lexemeLongDocMem 512 .zig hne

private theorem lexemeGrowMem_readable :
    ∀ k, k < 300 → lexemeDocPtr.Readable lexemeGrowMem (0 + k) := by
  intro k hk
  have hread := lexemeLongDocMem_readable_of_lt (len := 300) (by decide) k hk
  exact Ptr.Readable.of_cells_eq lexemeGrowMem_docCells hread

private theorem lexemeGrow_scratchEnsure :
    scratchEnsure m1Alloc lexemeLongDocMem ScratchState.empty 301 =
      .ok (some lexemeGrowPtr) ⟨some lexemeGrowPtr, 512⟩ lexemeGrowMem := by
  have hnot : ¬ (301 ≤ ScratchState.residentCap ScratchState.empty) := by decide
  have hg : growCapAux (301 + 1)
      (if ScratchState.empty.cap = 0 then scratchInlineCap else ScratchState.empty.cap) 301 =
      some 512 := by decide
  unfold scratchEnsure
  rw [if_neg hnot]
  dsimp only
  rw [hg]
  simp only [m1Alloc]
  rfl

theorem witness_cString_heap_growth :
    ∃ m' : Mem,
      lexemeGrowPtr = (lexemeLongDocMem.alloc 512 .zig).1 ∧
      lexemeLongDocMem.cells lexemeGrowPtr.prov.id = none ∧
      cStringSource m1Alloc lexemeLongDocMem ScratchState.empty lexemeInline
          lexemeDocPtr 0 300 =
        .ok (some lexemeGrowPtr) ⟨some lexemeGrowPtr, 512⟩ m' lexemeInline
          (cStringDocSlice lexemeLongDocMem lexemeDocPtr 0 300 ++ [0]) ∧
      (∃ c : Cell, m'.cells lexemeGrowPtr.prov.id = some c ∧
        c.gen = lexemeGrowPtr.prov.gen ∧ c.owner = .zig ∧ c.extent = 512 ∧
        c.refs = 0 ∧ c.borrows = 0) ∧
      CStringContentAt m' lexemeInline (some lexemeGrowPtr) lexemeDocPtr 0 300 ∧
      (∀ j, j < 301 →
        (cStringDocSlice lexemeLongDocMem lexemeDocPtr 0 300 ++ [0]).getD j 0 = 0) ∧
      m'.cells lexemeDocPtr.prov.id = lexemeLongDocMem.cells lexemeDocPtr.prov.id := by
  obtain ⟨m1', hfin, hwf1, _, _, _, _⟩ :=
    cStringHeapFinish_spec (p := lexemeGrowPtr) (doc := lexemeDocPtr)
      (start := 0) (len := 300) (m := lexemeGrowMem)
      lexemeGrowMem_WF rfl lexemeGrowMem_readable
      (by
        unfold lexemeGrowPtr lexemeGrowAlloc
        exact Mem.alloc_ptr_offset lexemeLongDocMem 512 .zig)
      (by
        unfold lexemeGrowPtr lexemeGrowAlloc
        exact Mem.alloc_ptr_width lexemeLongDocMem 512 .zig)
      (by
        unfold lexemeGrowPtr lexemeGrowAlloc
        exact Mem.alloc_ptr_not_const lexemeLongDocMem 512 .zig)
      (by
        obtain ⟨c, hc, hgen, _, hext, _, _⟩ :=
          Mem.alloc_cell_full lexemeLongDocMem 512 .zig
        refine ⟨c, ?_, hgen, ?_⟩
        · change lexemeGrowMem.cells lexemeGrowPtr.prov.id = some c
          exact hc
        · change 300 + 1 ≤ c.extent
          rw [hext]
          decide)
      (by
        have hid : lexemeGrowPtr.prov.id = 8 := lexemeGrowAlloc_id
        rw [hid]
        decide)
  have hsrc : cStringSource m1Alloc lexemeLongDocMem ScratchState.empty lexemeInline
      lexemeDocPtr 0 300 =
      .ok (some lexemeGrowPtr) ⟨some lexemeGrowPtr, 512⟩ m1' lexemeInline
        (cStringDocSlice lexemeLongDocMem lexemeDocPtr 0 300 ++ [0]) := by
    unfold cStringSource
    rw [lexemeGrow_scratchEnsure]
    simp only
    rw [hfin]
  have hc := cStringSource_contract (A := m1Alloc) (inline := lexemeInline)
    (m := lexemeLongDocMem) (s := ScratchState.empty)
    (doc := lexemeDocPtr) (start := 0) (len := 300)
    m1Alloc_admissible lexemeLongDocMem_WF (scratchEmpty_WF lexemeLongDocMem) rfl
    (lexemeLongDocMem_readable_of_lt (len := 300) (by decide))
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide)
  dsimp only at hc
  rcases hc with ⟨_, _, hok⟩
  obtain ⟨_, hcontLen, _, _, _, hdocCells, _, hCA, hslot, _, _⟩ :=
    hok (some lexemeGrowPtr) ⟨some lexemeGrowPtr, 512⟩ m1' lexemeInline _ hsrc
  have hp := hslot lexemeGrowPtr rfl
  have hzero : ∀ j, j < 301 →
      (cStringDocSlice lexemeLongDocMem lexemeDocPtr 0 300 ++ [0]).getD j 0 = 0 := by
    intro j hj
    by_cases hlt : j < 300
    · rw [cStringContent_getD_lt hlt]
      simp [memByte, lexemeLongDocMem, singleCellMem, lexemeDocPtr, lexemeLongDocCell]
    · have hj300 : j = 300 := by omega
      subst hj300
      exact cStringContent_getD_len lexemeLongDocMem lexemeDocPtr 0 300
  have hfreshOld : lexemeLongDocMem.cells lexemeGrowPtr.prov.id = none := by
    rw [lexemeGrowAlloc_id]
    simp [lexemeLongDocMem, singleCellMem]
  refine ⟨m1', rfl, hfreshOld, hsrc, ?_, hCA, hzero, hdocCells⟩
  · refine ⟨Classical.choose hp.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Classical.choose_spec hp.2.2.2.2 |>.1
    · exact Classical.choose_spec hp.2.2.2.2 |>.2.1
    · exact Classical.choose_spec hp.2.2.2.2 |>.2.2.1
    · exact Classical.choose_spec hp.2.2.2.2 |>.2.2.2.1
    · exact Classical.choose_spec hp.2.2.2.2 |>.2.2.2.2.1
    · exact Classical.choose_spec hp.2.2.2.2 |>.2.2.2.2.2

/-! ### 4. `cString` allocation failure -/

theorem witness_cString_fail :
    cStringSource lexemeNoAlloc lexemeLongDocMem ScratchState.empty lexemeInline
        lexemeDocPtr 0 256 =
      .fail lexemeLongDocMem ScratchState.empty lexemeInline ∧
    scratchEnsure lexemeNoAlloc lexemeLongDocMem ScratchState.empty 257 =
      .fail lexemeLongDocMem ∧
    lexemeLongDocMem.WF ∧ ScratchState.empty.WF lexemeLongDocMem ∧
    (∀ m' s' inline',
      cStringSource lexemeNoAlloc lexemeLongDocMem ScratchState.empty lexemeInline
          lexemeDocPtr 0 256 = .fail m' s' inline' →
      m' = lexemeLongDocMem ∧ s' = ScratchState.empty ∧ inline' = lexemeInline) := by
  have hnot : ¬ (257 ≤ ScratchState.residentCap ScratchState.empty) := by decide
  have hg : growCapAux (257 + 1)
      (if ScratchState.empty.cap = 0 then scratchInlineCap else ScratchState.empty.cap) 257 =
      some 512 := by decide
  have hscr : scratchEnsure lexemeNoAlloc lexemeLongDocMem ScratchState.empty 257 =
      .fail lexemeLongDocMem := by
    unfold scratchEnsure
    rw [if_neg hnot]
    dsimp only
    rw [hg]
    simp [lexemeNoAlloc]
  have hsrc : cStringSource lexemeNoAlloc lexemeLongDocMem ScratchState.empty lexemeInline
      lexemeDocPtr 0 256 =
      .fail lexemeLongDocMem ScratchState.empty lexemeInline := by
    unfold cStringSource
    rw [hscr]
  have hc := cStringSource_contract (A := lexemeNoAlloc) (inline := lexemeInline)
    (m := lexemeLongDocMem) (s := ScratchState.empty)
    (doc := lexemeDocPtr) (start := 0) (len := 256)
    lexemeNoAlloc_admissible lexemeLongDocMem_WF (scratchEmpty_WF lexemeLongDocMem) rfl
    (lexemeLongDocMem_readable_of_lt (len := 256) (by decide))
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide)
  dsimp only at hc
  rcases hc with ⟨_, hfail, _⟩
  have hf := hfail _ _ _ hsrc
  refine ⟨hsrc, hscr, lexemeLongDocMem_WF, scratchEmpty_WF lexemeLongDocMem, ?_⟩
  intro m' s' inline' heq
  have hf' := hfail m' s' inline' heq
  exact ⟨hf'.1, hf'.2.1, hf'.2.2.1⟩

/-! ### 5. `newBigInt` success -/

theorem witness_newBigInt_success :
    Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))) ∧
      (∃ slot,
        (Except.ok 9 : Except Fail ObjId) = .ok 9 ∧
        (PyLong.ofNat 0).wellFormed ∧
        sampleInvocation.alloc 9 (.int (PyLong.ofNat 0)) =
          sampleInvocation.alloc 9 (.int (PyLong.ofNat 0)) ∧
        (sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))).owned =
          9 :: sampleInvocation.owned ∧
        CStringContentAt Mem.empty lexemeInlineZero slot lexemeDocPtr 0 0 ∧
        Mem.empty.WF ∧ ScratchState.empty.WF Mem.empty) ∧
      CellIs (sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))) 9
        (.int (PyLong.ofNat 0)) := by
  let t : Invocation := sampleInvocation.alloc 9 (.int (PyLong.ofNat 0))
  have hsrc := cStringSource_len_zero m1Alloc Mem.empty lexemeInline lexemeDocPtr
  have hCA := cStringContentAt_len_zero Mem.empty lexemeInline lexemeDocPtr
  have hlong : LongFromStringCall pinnedEnv sampleInvocation none (.ok 9) t := by
    refine ⟨longFromString_pre_none pinnedEnv sampleInvocation, Or.inl ?_⟩
    refine ⟨[], 9, PyLong.ofNat 0, ?_, PyLong.ofNat_wellFormed 0, rfl, rfl⟩
    exact longFromString_postOk_none pinnedEnv sampleInvocation (PyLong.ofNat 0)
      (PyLong.ofNat_wellFormed 0) (by decide) (by decide) (by decide)
  have hden : NewBigIntDenotes pinnedEnv m1Alloc sampleInvocation t Mem.empty Mem.empty
      ScratchState.empty ScratchState.empty lexemeInline lexemeInlineZero
      lexemeDocPtr 0 0 (.ok 9) := by
    right
    refine ⟨none, ScratchState.empty, Mem.empty, lexemeInlineZero, [0], ?_, ?_, ?_, hlong,
      rfl, rfl, rfl⟩
    · simpa [lexemeInlineZero] using hsrc
    · simp [cStringDocSlice]
    · simpa [lexemeInlineZero] using hCA
  have hc := newBigInt_contract (S := sampleSingletons) (E := pinnedEnv) (A := m1Alloc)
    m1Alloc_admissible Mem.empty_WF (scratchEmpty_WF Mem.empty) rfl
    (by intro k hk; omega)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_local hden
  rcases hc with ⟨hms, hbr⟩
  have hbranch : ∃ slot,
      (Except.ok 9 : Except Fail ObjId) = .ok 9 ∧
      (PyLong.ofNat 0).wellFormed ∧
      t = sampleInvocation.alloc 9 (.int (PyLong.ofNat 0)) ∧
      t.owned = 9 :: sampleInvocation.owned ∧
      CStringContentAt Mem.empty lexemeInlineZero slot lexemeDocPtr 0 0 ∧
      Mem.empty.WF ∧ ScratchState.empty.WF Mem.empty := by
    rcases hbr with ⟨hres, _, _, _, _, _, _⟩ | hok | hbad
    · cases hres
    · rcases hok with ⟨o, n, slot, hro, hn, ht, hown, hca, hwf, hswf⟩
      have ho : o = 9 := by
        injection hro with h
        exact h.symm
      subst ho
      exact ⟨slot, rfl, PyLong.ofNat_wellFormed 0, rfl, hown, hca, hwf, hswf⟩
    · rcases hbad with ⟨e, slot, hres, _, _, _, _, _⟩
      cases hres
  have hcell : CellIs t 9 (.int (PyLong.ofNat 0)) := by
    refine ⟨{ obj := .int (PyLong.ofNat 0), refcnt := 1, immortal := false }, ?_, rfl⟩
    unfold t Invocation.alloc
    rw [Heap.lookup_append_of_none
      (Heap.lookup_eq_none_of_not_mem_objects (by decide : 9 ∉ sampleInvocation.heap.objects))]
    simp
  refine ⟨hms, ?_, hcell⟩
  rcases hbranch with ⟨slot, hres, hn, ht, hown, hca, hwf, hswf⟩
  exact ⟨slot, hres, hn, ht, hown, hca, hwf, hswf⟩

/-! ### 6. `newBigInt` digit limit -/

theorem witness_newBigInt_digitLimit :
    Invocation.MultiSafe sampleSingletons
        (sampleInvocation.raise ⟨.value, "digit limit", none, none⟩) ∧
      (∃ e slot,
        (Except.error .pyError : Except Fail ObjId) = .error .pyError ∧
        e = ⟨.value, "digit limit", none, none⟩ ∧
        sampleInvocation.raise ⟨.value, "digit limit", none, none⟩ =
          sampleInvocation.raise e ∧
        CStringContentAt Mem.empty lexemeInlineZero slot lexemeDocPtr 0 0 ∧
        Mem.empty.WF ∧ ScratchState.empty.WF Mem.empty) := by
  let eLim : PyErr := ⟨.value, "digit limit", none, none⟩
  let t : Invocation := sampleInvocation.raise eLim
  have hsrc := cStringSource_len_zero m1Alloc Mem.empty lexemeInline lexemeDocPtr
  have hCA := cStringContentAt_len_zero Mem.empty lexemeInline lexemeDocPtr
  have hlong : LongFromStringCall pinnedEnv sampleInvocation none (.error .pyError) t := by
    refine ⟨longFromString_pre_none pinnedEnv sampleInvocation, Or.inr ?_⟩
    refine ⟨[], eLim, ?_, rfl, rfl, rfl⟩
    simpa [eLim] using longFromString_postErr_none pinnedEnv sampleInvocation
  have hden : NewBigIntDenotes pinnedEnv m1Alloc sampleInvocation t Mem.empty Mem.empty
      ScratchState.empty ScratchState.empty lexemeInline lexemeInlineZero
      lexemeDocPtr 0 0 (.error .pyError) := by
    right
    refine ⟨none, ScratchState.empty, Mem.empty, lexemeInlineZero, [0], ?_, ?_, ?_, hlong,
      rfl, rfl, rfl⟩
    · simpa [lexemeInlineZero] using hsrc
    · simp [cStringDocSlice]
    · simpa [lexemeInlineZero] using hCA
  have hc := newBigInt_contract (S := sampleSingletons) (E := pinnedEnv) (A := m1Alloc)
    m1Alloc_admissible Mem.empty_WF (scratchEmpty_WF Mem.empty) rfl
    (by intro k hk; omega)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_local hden
  rcases hc with ⟨hms, hbr⟩
  refine ⟨hms, ?_⟩
  rcases hbr with ⟨hres, _, _, _, _, _, _⟩ | hok | hbad
  · cases hres
  · rcases hok with ⟨o, n, slot, hres, _, _, _, _, _, _⟩
    cases hres
  · rcases hbad with ⟨e, slot, hres, he, ht, hca, hwf, hswf⟩
    exact ⟨e, slot, hres, he, ht, hca, hwf, hswf⟩

/-! ### 7. `newFloatLexeme` success -/

private def sampleNoErr : Invocation := { sampleInvocation with err := none }

theorem witness_newFloatLexeme_success :
    Invocation.MultiSafe sampleSingletons
        (sampleNoErr.alloc 9 (.float (Float.ofBits 0))) ∧
      Mem.empty.WF ∧ ScratchState.empty.WF Mem.empty ∧
      (∃ slot,
        CStringContentAt Mem.empty lexemeInlineZero slot lexemeDocPtr 0 0 ∧
        ∃ o f,
          (Except.ok 9 : Except Fail ObjId) = .ok o ∧
          sampleNoErr.alloc 9 (.float (Float.ofBits 0)) =
            sampleNoErr.alloc o (.float f) ∧
          (sampleNoErr.alloc 9 (.float (Float.ofBits 0))).owned =
            o :: sampleNoErr.owned) := by
  let t : Invocation := sampleNoErr.alloc 9 (.float (Float.ofBits 0))
  have hsrc := cStringSource_len_zero m1Alloc Mem.empty lexemeInline lexemeDocPtr
  have hCA := cStringContentAt_len_zero Mem.empty lexemeInline lexemeDocPtr
  have hcall : FloatLexemeCallDenotes pinnedEnv sampleNoErr none (.ok 9) t := by
    refine ⟨stringToDouble_pre_none pinnedEnv sampleNoErr, Or.inr (Or.inr ?_)⟩
    refine ⟨0, sampleNoErr, [], stringToDouble_postOk_fp0 pinnedEnv sampleNoErr,
      errOccurred_postOk_null pinnedEnv sampleNoErr rfl, floatFromDouble_pre_zero pinnedEnv sampleNoErr,
      Or.inl ?_⟩
    refine ⟨[], 9, ?_, rfl⟩
    exact floatFromDouble_postOk_zero pinnedEnv sampleNoErr (by decide) (by decide) (by decide)
  have hden : NewFloatLexemeDenotes pinnedEnv m1Alloc sampleNoErr t Mem.empty Mem.empty
      ScratchState.empty ScratchState.empty lexemeInline lexemeInlineZero
      lexemeDocPtr 0 0 (.ok 9) := by
    right
    refine ⟨none, ScratchState.empty, Mem.empty, lexemeInlineZero, [0], ?_, ?_, ?_, rfl, rfl, rfl, hcall⟩
    · simpa [lexemeInlineZero] using hsrc
    · simp [cStringDocSlice]
    · simpa [lexemeInlineZero] using hCA
  have hc := newFloatLexeme_contract (S := sampleSingletons) (E := pinnedEnv) (A := m1Alloc)
    m1Alloc_admissible Mem.empty_WF (scratchEmpty_WF Mem.empty) rfl
    (by intro k hk; omega)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_noerr_local hden
  rcases hc with ⟨hms, hwf, hswf, _⟩
  refine ⟨hms, hwf, hswf, ?_⟩
  refine ⟨none, ?_, 9, Float.ofBits 0, rfl, rfl, rfl⟩
  simpa [lexemeInlineZero] using hCA

/-! ### 8. `newFloatLexeme` invalid lexeme -/

theorem witness_newFloatLexeme_invalid :
    Invocation.MultiSafe sampleSingletons
        (sampleNoErr.raise ⟨.value, "invalid", none, none⟩) ∧
      Mem.empty.WF ∧ ScratchState.empty.WF Mem.empty ∧
      (∃ slot,
        CStringContentAt Mem.empty lexemeInlineZero slot lexemeDocPtr 0 0 ∧
        (Except.error .pyError : Except Fail ObjId) = .error .pyError ∧
        (sampleNoErr.raise ⟨.value, "invalid", none, none⟩).owned = sampleNoErr.owned ∧
        (∃ e,
          sampleNoErr.raise ⟨.value, "invalid", none, none⟩ = sampleNoErr.raise e ∧
          e = ⟨.value, "invalid", none, none⟩)) := by
  let eInv : PyErr := ⟨.value, "invalid", none, none⟩
  let t : Invocation := sampleNoErr.raise eInv
  have hsrc := cStringSource_len_zero m1Alloc Mem.empty lexemeInline lexemeDocPtr
  have hCA := cStringContentAt_len_zero Mem.empty lexemeInline lexemeDocPtr
  have hcall : FloatLexemeCallDenotes pinnedEnv sampleNoErr none (.error .pyError) t := by
    refine ⟨stringToDouble_pre_none pinnedEnv sampleNoErr, Or.inr (Or.inl ?_)⟩
    refine ⟨[], eInv, sampleNoErr.raise eInv, 9, ?_, rfl, ?_, rfl, rfl⟩
    · simpa [eInv] using stringToDouble_postErr_invalid pinnedEnv sampleNoErr
    · simpa [eInv] using
        errOccurred_postOk_borrow pinnedEnv (sampleNoErr.raise eInv) eInv 9 rfl
  have hden : NewFloatLexemeDenotes pinnedEnv m1Alloc sampleNoErr t Mem.empty Mem.empty
      ScratchState.empty ScratchState.empty lexemeInline lexemeInlineZero
      lexemeDocPtr 0 0 (.error .pyError) := by
    right
    refine ⟨none, ScratchState.empty, Mem.empty, lexemeInlineZero, [0], ?_, ?_, ?_, rfl, rfl, rfl, hcall⟩
    · simpa [lexemeInlineZero] using hsrc
    · simp [cStringDocSlice]
    · simpa [lexemeInlineZero] using hCA
  have hc := newFloatLexeme_contract (S := sampleSingletons) (E := pinnedEnv) (A := m1Alloc)
    m1Alloc_admissible Mem.empty_WF (scratchEmpty_WF Mem.empty) rfl
    (by intro k hk; omega)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_noerr_local hden
  rcases hc with ⟨hms, hwf, hswf, _⟩
  refine ⟨hms, hwf, hswf, ?_⟩
  refine ⟨none, ?_, rfl, rfl, ?_⟩
  · simpa [lexemeInlineZero] using hCA
  · exact ⟨eInv, rfl, rfl⟩

/-! ### 9. `newFloatLexeme` pre-existing error -/

private def sampleErr : PyErr :=
  { cls := .jsonDecode, message := "unexpectedByte", value := some 6, traceback := none }

theorem witness_newFloatLexeme_preExistingError :
    Invocation.MultiSafe sampleSingletons sampleInvocation ∧
      Mem.empty.WF ∧ ScratchState.empty.WF Mem.empty ∧
      (∃ slot,
        CStringContentAt Mem.empty lexemeInlineZero slot lexemeDocPtr 0 0 ∧
        (Except.error .pyError : Except Fail ObjId) = .error .pyError ∧
        sampleInvocation.owned = sampleInvocation.owned ∧
        (∃ eD, sampleInvocation.err = some eD ∧ sampleInvocation = sampleInvocation)) := by
  let s : Invocation := sampleInvocation
  let t : Invocation := sampleInvocation
  have hsrc := cStringSource_len_zero m1Alloc Mem.empty lexemeInline lexemeDocPtr
  have hCA := cStringContentAt_len_zero Mem.empty lexemeInline lexemeDocPtr
  have hcall : FloatLexemeCallDenotes pinnedEnv sampleInvocation none (.error .pyError) t := by
    refine ⟨stringToDouble_pre_none pinnedEnv sampleInvocation, Or.inl ?_⟩
    refine ⟨0, sampleInvocation, [], 9,
      stringToDouble_postOk_fp0 pinnedEnv sampleInvocation,
      errOccurred_postOk_borrow pinnedEnv sampleInvocation sampleErr 9 rfl,
      rfl, rfl⟩
  have hden : NewFloatLexemeDenotes pinnedEnv m1Alloc sampleInvocation t Mem.empty Mem.empty
      ScratchState.empty ScratchState.empty lexemeInline lexemeInlineZero
      lexemeDocPtr 0 0 (.error .pyError) := by
    right
    refine ⟨none, ScratchState.empty, Mem.empty, lexemeInlineZero, [0], ?_, ?_, ?_, rfl, rfl, rfl, hcall⟩
    · simpa [lexemeInlineZero] using hsrc
    · simp [cStringDocSlice]
    · simpa [lexemeInlineZero] using hCA
  have hc := newFloatLexeme_contract (S := sampleSingletons) (E := pinnedEnv) (A := m1Alloc)
    m1Alloc_admissible Mem.empty_WF (scratchEmpty_WF Mem.empty) rfl
    (by intro k hk; omega)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_local hden
  rcases hc with ⟨hms, hwf, hswf, _⟩
  refine ⟨hms, hwf, hswf, ?_⟩
  refine ⟨none, ?_, rfl, rfl, ?_⟩
  · simpa [lexemeInlineZero] using hCA
  · exact ⟨sampleErr, rfl, rfl⟩

/-! ### 10. `newFloatLexeme` float allocation failure -/

theorem witness_newFloatLexeme_floatFailure :
    Invocation.MultiSafe sampleSingletons
        (sampleNoErr.raise ⟨.memory, "float", none, none⟩) ∧
      Mem.empty.WF ∧ ScratchState.empty.WF Mem.empty ∧
      (∃ slot,
        CStringContentAt Mem.empty lexemeInlineZero slot lexemeDocPtr 0 0 ∧
        (Except.error .pyError : Except Fail ObjId) = .error .pyError ∧
        (sampleNoErr.raise ⟨.memory, "float", none, none⟩).owned = sampleNoErr.owned ∧
        (∃ eF,
          sampleNoErr.raise ⟨.memory, "float", none, none⟩ = sampleNoErr.raise eF ∧
          eF = ⟨.memory, "float", none, none⟩)) := by
  let eF : PyErr := ⟨.memory, "float", none, none⟩
  let t : Invocation := sampleNoErr.raise eF
  have hsrc := cStringSource_len_zero m1Alloc Mem.empty lexemeInline lexemeDocPtr
  have hCA := cStringContentAt_len_zero Mem.empty lexemeInline lexemeDocPtr
  have hcall : FloatLexemeCallDenotes pinnedEnv sampleNoErr none (.error .pyError) t := by
    refine ⟨stringToDouble_pre_none pinnedEnv sampleNoErr, Or.inr (Or.inr ?_)⟩
    refine ⟨0, sampleNoErr, [], stringToDouble_postOk_fp0 pinnedEnv sampleNoErr,
      errOccurred_postOk_null pinnedEnv sampleNoErr rfl, floatFromDouble_pre_zero pinnedEnv sampleNoErr,
      Or.inr ?_⟩
    refine ⟨[], eF, ?_, rfl, rfl, rfl⟩
    simpa [eF] using floatFromDouble_postErr_float pinnedEnv sampleNoErr
  have hden : NewFloatLexemeDenotes pinnedEnv m1Alloc sampleNoErr t Mem.empty Mem.empty
      ScratchState.empty ScratchState.empty lexemeInline lexemeInlineZero
      lexemeDocPtr 0 0 (.error .pyError) := by
    right
    refine ⟨none, ScratchState.empty, Mem.empty, lexemeInlineZero, [0], ?_, ?_, ?_, rfl, rfl, rfl, hcall⟩
    · simpa [lexemeInlineZero] using hsrc
    · simp [cStringDocSlice]
    · simpa [lexemeInlineZero] using hCA
  have hc := newFloatLexeme_contract (S := sampleSingletons) (E := pinnedEnv) (A := m1Alloc)
    m1Alloc_admissible Mem.empty_WF (scratchEmpty_WF Mem.empty) rfl
    (by intro k hk; omega)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_noerr_local hden
  rcases hc with ⟨hms, hwf, hswf, _⟩
  refine ⟨hms, hwf, hswf, ?_⟩
  refine ⟨none, ?_, rfl, rfl, ?_⟩
  · simpa [lexemeInlineZero] using hCA
  · exact ⟨eF, rfl, rfl⟩

#print axioms cStringPtrScalar_pos
#print axioms witness_cString_inline
#print axioms witness_cString_heap_reuse
#print axioms witness_cString_heap_growth
#print axioms witness_cString_fail
#print axioms witness_newBigInt_success
#print axioms witness_newBigInt_digitLimit
#print axioms witness_newFloatLexeme_success
#print axioms witness_newFloatLexeme_invalid
#print axioms witness_newFloatLexeme_preExistingError
#print axioms witness_newFloatLexeme_floatFailure
#print axioms cStringSource_contract
#print axioms newBigInt_contract
#print axioms floatBitsInt_range
#print axioms float_ofBits_floatBitsInt
#print axioms newFloatLexeme_contract
