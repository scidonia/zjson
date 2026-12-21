/-
Prerequisite byte models for the builder constructors `newBigInt`,
`newFloatLexeme` and `newUtf8String`.

This module is a model-level prerequisite: it states strengthened byte-oracle
denotations for the three constructors and proves memory-safety consequences
(with the float sibling also carrying the ownership post), without claiming
to discharge the CPython implementation.  The source-level contracts that
close the `newBigInt`, `newFloatLexeme` and `newUtf8String` rows against the
M1 `Mem`/`Ptr` image live in `BuilderByteSourceContracts`; the former
builder/input wall row `zigolean_tiny_materialize` is closed by
`BuilderSourceWalls/TinyRunClosure` and recorded in
`closedBuilderTinyMaterializeWalls`, while `KeyCache` is closed by
`KeyCacheSourceContracts` and `KeyCacheClosure`.

The three prerequisite constructor models are:

* `newBigInt` uses `parseDecimalLong` on the copied NUL-terminated C string;
  the model covers signed decimal digit runs and the 4300-digit limit, and the
  `.invalid` branch is an explicit model extension beyond `Api.lean`'s
  digit-limit-only post;
* `newUtf8String` uses the caller-supplied `ByteOracle`; the oracle-to-M1
  memory provenance link is a separate obligation and is not supplied here;
* `newFloatLexeme` uses `floatOfDecimalBytes` on the parser-validated JSON
  decimal lexeme domain, then checks `PyErr_Occurred` and allocates through
  `PyFloat_FromDouble`.

`cStringByteOracle` relates the cString scratch bytes to the copied document
slice, but the CPython exact postconditions are assumptions to be discharged
separately.  Witnesses here cover model functions and inner call predicates;
`BuilderByteSourceContracts` instantiates the source-level `cStringSource`
success and failure branches with concrete M1 memory witnesses. -/
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.BuilderLexemeContracts
import Zjson.CPython.ConversionModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Byte oracle induced by the cString scratch buffer -/

/-- The byte oracle for the pointer returned by `cString`: pointer value is
irrelevant, offset `i` reads the scratch buffer byte `cStringBufferByte`. -/
def cStringByteOracle (m : Mem) (inline : Nat → UInt8) (slot : Option Ptr) :
    ByteOracle :=
  { read := fun _ i => cStringBufferByte m inline slot i }

theorem cStringByteOracle_slice_eq {m : Mem} {inline : Nat → UInt8}
    {slot : Option Ptr} {doc : Ptr} {start len : Nat}
    (h : CStringContentAt m inline slot doc start len) :
    (cStringByteOracle m inline slot).slice (cStringPtrScalar slot) (len + 1) =
      cStringDocSlice m doc start len ++ [0] := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < len + 1
  · have hk1 : k < ((cStringByteOracle m inline slot).slice
        (cStringPtrScalar slot) (len + 1)).length := by
      simpa [ByteOracle.slice] using hk
    have hk2 : k < (cStringDocSlice m doc start len ++ [0]).length := by
      simp [cStringDocSlice]; omega
    rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
    simp only [ByteOracle.slice, cStringByteOracle, List.getElem_map,
      List.getElem_range]
    have hget := h.1 k hk2
    have hd : (cStringDocSlice m doc start len ++ [0]).getD k 0 =
        (cStringDocSlice m doc start len ++ [0])[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      rfl
    rw [Option.some.injEq]
    exact hget.trans hd
  · have hk1 : ¬ k < ((cStringByteOracle m inline slot).slice
        (cStringPtrScalar slot) (len + 1)).length := by
      simpa [ByteOracle.slice] using hk
    have hk2 : ¬ k < (cStringDocSlice m doc start len ++ [0]).length := by
      simp [cStringDocSlice]; omega
    rw [List.getElem?_eq_none_iff.mpr (by omega),
      List.getElem?_eq_none_iff.mpr (by omega)]

/-! ## `newBigInt` prerequisite byte model -/

/-- The CPython `PyLong_FromString` call on the copied C string bytes. -/
def LongFromStringByteCall (E : Env) (s : Invocation) (slot : Option Ptr)
    (content : List UInt8) (res : Except Fail ObjId) (t : Invocation) : Prop :=
  let args := [.num (cStringPtrScalar slot), .num 0, .num 10]
  (longFromString E).pre s args ∧
  match parseDecimalLong content with
  | .ok v =>
      ∃ out o n, (longFromString E).postOk s args (.newRef o) out t ∧
        n = PyLong.ofInt v ∧ n.wellFormed ∧
        t = s.alloc o (.int n) ∧ res = .ok o
  | .digitLimit =>
      ∃ out e, (longFromString E).postErr s args .null out e t ∧
        e = ⟨.value, "digit limit", none, none⟩ ∧ t = s.raise e ∧
        res = .error .pyError
  | .invalid =>
      res = .error .pyError ∧
        ∃ e, e = ⟨.value, "invalid", none, none⟩ ∧ t = s.raise e

/-- The exact byte call refines the original call contract except for the
explicitly added invalid-syntax error branch. -/
theorem longFromStringByteCall_refines {E : Env} {s : Invocation}
    {slot : Option Ptr} {content : List UInt8}
    {res : Except Fail ObjId} {t : Invocation}
    (h : LongFromStringByteCall E s slot content res t) :
    LongFromStringCall E s slot res t ∨
      (parseDecimalLong content = .invalid ∧
        ∃ e, e = ⟨.value, "invalid", none, none⟩ ∧
          t = s.raise e ∧ res = .error .pyError) := by
  unfold LongFromStringByteCall LongFromStringCall at *
  rcases h with ⟨hpre, hbody⟩
  cases hp : parseDecimalLong content with
  | ok v =>
      simp only [hp] at hbody
      left
      refine ⟨hpre, Or.inl ?_⟩
      obtain ⟨out, o, n, hpost, hn, hnwf, ht, hres⟩ := hbody
      exact ⟨out, o, n, hpost, hnwf, ht, hres⟩
  | digitLimit =>
      simp only [hp] at hbody
      left
      refine ⟨hpre, Or.inr ?_⟩
      obtain ⟨out, e, hpost, he, ht, hres⟩ := hbody
      exact ⟨out, e, hpost, he, ht, hres⟩
  | invalid =>
      simp only [hp] at hbody
      right
      obtain ⟨hres, e, he, ht⟩ := hbody
      exact ⟨rfl, e, he, ht, hres⟩

/-- The exact byte denotation of `newBigInt` over the `cString` source. -/
def NewBigIntByteDenotes (E : Env) (A : AllocOp) (s t : Invocation)
    (m m' : Mem) (scr scr' : ScratchState) (inline inline' : Nat → UInt8)
    (doc : Ptr) (start len : Nat) (res : Except Fail ObjId) : Prop :=
  (∃ mF sF inlineF,
    cStringSource A m scr inline doc start len = .fail mF sF inlineF ∧
    res = .error .noMemory ∧ m' = mF ∧ scr' = sF ∧ inline' = inlineF ∧ t = s) ∨
  ∃ slot scr1 m1 inline1 content,
    cStringSource A m scr inline doc start len = .ok slot scr1 m1 inline1 content ∧
    content = cStringDocSlice m doc start len ++ [0] ∧
    CStringContentAt m1 inline1 slot doc start len ∧
    LongFromStringByteCall E s slot content res t ∧
    scr' = scr1 ∧ m' = m1 ∧ inline' = inline1

theorem newBigInt_byte_contract {S : Singletons} {E : Env} {A : AllocOp}
    (hA : A.Admissible)
    {s t : Invocation} {m m' : Mem} {scr scr' : ScratchState}
    {inline inline' : Nat → UInt8} {doc : Ptr} {start len : Nat}
    {res : Except Fail ObjId}
    (hwf : m.WF) (hswf : scr.WF m) (hdocW : doc.width = 1)
    (hread : ∀ k, k < len → doc.Readable m (start + k))
    (hnoalias : ∀ p, scr.ptr = some p → doc.prov.id ≠ p.prov.id)
    (hlen : len + 1 ≤ maxUsize) (hs : Invocation.MultiSafe S s)
    (hden : NewBigIntByteDenotes E A s t m m' scr scr' inline inline'
      doc start len res) :
    Invocation.MultiSafe S t ∧ m'.WF ∧ scr'.WF m' ∧
      ((res = .error .noMemory ∧ m' = m ∧ scr' = scr ∧ inline' = inline ∧
          t = s) ∨
       (match parseDecimalLong (cStringDocSlice m doc start len ++ [0]) with
        | .ok v =>
            ∃ slot o, res = .ok o ∧
              t = s.alloc o (.int (PyLong.ofInt v)) ∧
              CStringContentAt m' inline' slot doc start len
        | .digitLimit =>
            ∃ slot e, res = .error .pyError ∧
              e = ⟨.value, "digit limit", none, none⟩ ∧
              t = s.raise e ∧
              CStringContentAt m' inline' slot doc start len
        | .invalid =>
            ∃ slot e, res = .error .pyError ∧
              e = ⟨.value, "invalid", none, none⟩ ∧
              t = s.raise e ∧
              CStringContentAt m' inline' slot doc start len)) := by
  have hc := cStringSource_contract (A := A) (inline := inline) hA hwf hswf
    hdocW hread hnoalias hlen
  dsimp only at hc
  rcases hc with ⟨hnofault, hfail, hok⟩
  unfold NewBigIntByteDenotes at hden
  rcases hden with
    ⟨mF, sF, inlineF, hscrFail, hres, hFm', hFs', hFinl', hFt⟩ |
    ⟨slot, scr1, m1, inline1, content, hscrOk, hcontent, hcontentAt, hlong,
      hscr', hm', hinline'⟩
  · obtain ⟨hmF, hsF, hinlF, hscrFailM, hwfF, hswfF⟩ :=
      hfail mF sF inlineF hscrFail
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
    unfold LongFromStringByteCall at hlong
    rcases hlong with ⟨hpre, hlong⟩
    have hcontentSlice : content = cStringDocSlice m doc start len ++ [0] := hcontent
    subst content
    -- Evaluate the parse cases.
    cases hparseC : parseDecimalLong (cStringDocSlice m doc start len ++ [0]) with
    | ok v =>
        simp only [hparseC] at hlong
        obtain ⟨out, o, n, hpostOk, hn, hnwf, ht, hres⟩ := hlong
        unfold longFromString at hpostOk
        rcases hpostOk with ⟨o', n', hr', hn', hfHeap, hfOwned, hfBor, ht'⟩
        have hoo : o = o' := by injection hr'
        have hfHeap' : o ∉ s.heap.objects := by rw [hoo]; exact hfHeap
        have hfOwned' : o ∉ s.owned := by rw [hoo]; exact hfOwned
        have hfBor' : o ∉ s.borrowed := by rw [hoo]; exact hfBor
        have hn' : (PyLong.ofInt v).wellFormed := PyLong.ofInt_wellFormed v
        have hpostAlloc : AllocPost s (.int (PyLong.ofInt v)) (.newRef o) t :=
          ⟨o, rfl, hfHeap', hfOwned', hfBor', by rw [← hn]; exact ht⟩
        have hms := allocPost_multiSafe hs hpostAlloc hn' rfl rfl
          (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        refine ⟨hms, hm1wf, hscr1wf, Or.inr ?_⟩
        simp only [hparseC]
        exact ⟨slot, o, hres, by rw [← hn]; exact ht, hcontentAt'⟩
    | digitLimit =>
        simp only [hparseC] at hlong
        obtain ⟨out, e, hpostErr, he, ht, hres⟩ := hlong
        have hms := (raise_multiSafe_error_contract (cls := .value)
          (name := "digit limit") hs (r := .null) rfl he ht).1
        refine ⟨hms, hm1wf, hscr1wf, Or.inr ?_⟩
        simp only [hparseC]
        exact ⟨slot, e, hres, he, ht, hcontentAt'⟩
    | invalid =>
        simp only [hparseC] at hlong
        obtain ⟨hres, e, he, ht⟩ := hlong
        have hms := (raise_multiSafe_error_contract (cls := .value)
          (name := "invalid") hs (r := .null) rfl he ht).1
        refine ⟨hms, hm1wf, hscr1wf, Or.inr ?_⟩
        simp only [hparseC]
        exact ⟨slot, e, hres, he, ht, hcontentAt'⟩

/-! ## `newFloatLexeme` prerequisite byte model -/

/-- The CPython call sequence of `newFloatLexeme`: `PyOS_string_to_double`
followed by `PyErr_Occurred` and `PyFloat_FromDouble`, with the numeric result
tied to `floatOfDecimalBytes` over the copied C string bytes. -/
def FloatLexemeByteCall (E : Env) (s : Invocation) (slot : Option Ptr)
    (content : List UInt8) (res : Except Fail ObjId) (t : Invocation) : Prop :=
  let args := [.num (cStringPtrScalar slot), .num 0, .obj none]
  (stringToDouble E).pre s args ∧
  match floatOfDecimalBytes content with
  | some f =>
      ((∃ out tD x, (stringToDouble E).postOk s args (.fp f) out tD ∧
          (errOccurred E).postOk tD [] (.borrow x) [] t ∧ t = tD ∧
          res = .error .pyError) ∨
       (∃ out tD, (stringToDouble E).postOk s args (.fp f) out tD ∧
          (errOccurred E).postOk tD [] .null [] tD ∧
          (floatFromDouble E).pre tD [.num (floatBitsInt f)] ∧
          ((∃ outF o, (floatFromDouble E).postOk tD [.num (floatBitsInt f)]
              (.newRef o) outF t ∧ res = .ok o) ∨
           (∃ outF eF, (floatFromDouble E).postErr tD [.num (floatBitsInt f)]
              .null outF eF t ∧
              eF = ⟨.memory, "float", none, none⟩ ∧ t = tD.raise eF ∧
              res = .error .pyError))))
  | none =>
      ∃ out eD tD x, (stringToDouble E).postErr s args (.fp 0) out eD tD ∧
        eD = ⟨.value, "invalid", none, none⟩ ∧
        (errOccurred E).postOk tD [] (.borrow x) [] t ∧ t = tD ∧
        res = .error .pyError

/-- The exact byte float call refines the original `FloatLexemeCallDenotes`
by dropping the content tie, retaining all three source error/success branches. -/
theorem floatLexemeByteCall_refines {E : Env} {s : Invocation}
    {slot : Option Ptr} {content : List UInt8}
    {res : Except Fail ObjId} {t : Invocation}
    (h : FloatLexemeByteCall E s slot content res t) :
    FloatLexemeCallDenotes E s slot res t := by
  unfold FloatLexemeByteCall FloatLexemeCallDenotes at *
  rcases h with ⟨hpre, hbody⟩
  cases hf : floatOfDecimalBytes content with
  | some f =>
      simp only [hf] at hbody
      refine ⟨hpre, ?_⟩
      rcases hbody with hpreErr | hnormal
      · left
        obtain ⟨out, tD, x, hstd, herr, htD, hres⟩ := hpreErr
        exact ⟨f, tD, out, x, hstd, herr, htD, hres⟩
      · right
        right
        obtain ⟨out, tD, hstd, herr, hpreF, hff⟩ := hnormal
        refine ⟨f, tD, out, hstd, herr, hpreF, ?_⟩
        rcases hff with hok | herrF
        · left
          obtain ⟨outF, o, hpostF, hres⟩ := hok
          exact ⟨outF, o, hpostF, hres⟩
        · right
          obtain ⟨outF, eF, hpostF, heF, htF, hres⟩ := herrF
          exact ⟨outF, eF, hpostF, heF, htF, hres⟩
  | none =>
      simp only [hf] at hbody
      refine ⟨hpre, Or.inr (Or.inl ?_)⟩
      rcases hbody with ⟨out, eD, tD, x, hstd, heD, herr, htD, hres⟩
      exact ⟨out, eD, tD, x, hstd, heD, herr, htD, hres⟩

/-- The exact byte denotation of `newFloatLexeme` over the `cString` source. -/
def NewFloatLexemeByteDenotes (E : Env) (A : AllocOp) (s t : Invocation)
    (m m' : Mem) (scr scr' : ScratchState) (inline inline' : Nat → UInt8)
    (doc : Ptr) (start len : Nat) (res : Except Fail ObjId) : Prop :=
  (∃ mF sF inlineF,
    cStringSource A m scr inline doc start len = .fail mF sF inlineF ∧
    res = .error .noMemory ∧ m' = mF ∧ scr' = sF ∧ inline' = inlineF ∧ t = s) ∨
  ∃ slot scr1 m1 inline1 content,
    cStringSource A m scr inline doc start len = .ok slot scr1 m1 inline1 content ∧
    content = cStringDocSlice m doc start len ++ [0] ∧
    CStringContentAt m1 inline1 slot doc start len ∧
    FloatLexemeByteCall E s slot content res t ∧
    scr' = scr1 ∧ m' = m1 ∧ inline' = inline1

theorem newFloatLexeme_byte_contract {S : Singletons} {E : Env} {A : AllocOp}
    (hA : A.Admissible)
    {s t : Invocation} {m m' : Mem} {scr scr' : ScratchState}
    {inline inline' : Nat → UInt8} {doc : Ptr} {start len : Nat}
    {res : Except Fail ObjId}
    (hwf : m.WF) (hswf : scr.WF m) (hdocW : doc.width = 1)
    (hread : ∀ k, k < len → doc.Readable m (start + k))
    (hnoalias : ∀ p, scr.ptr = some p → doc.prov.id ≠ p.prov.id)
    (hlen : len + 1 ≤ maxUsize) (hs : Invocation.MultiSafe S s)
    (hden : NewFloatLexemeByteDenotes E A s t m m' scr scr' inline inline'
      doc start len res) :
    Invocation.MultiSafe S t ∧ m'.WF ∧ scr'.WF m' ∧
      ((res = .error .noMemory ∧ m' = m ∧ scr' = scr ∧ inline' = inline ∧
          t = s) ∨
       (∃ slot, CStringContentAt m' inline' slot doc start len ∧
          ((∃ o f, res = .ok o ∧
              floatOfDecimalBytes (cStringDocSlice m doc start len ++ [0]) = some f ∧
              t = s.alloc o (.float f) ∧ t.owned = o :: s.owned) ∨
           (res = .error .pyError ∧ t.owned = s.owned ∧
              ((∃ e, t = s.raise e ∧ e = ⟨.value, "invalid", none, none⟩ ∧
                  floatOfDecimalBytes (cStringDocSlice m doc start len ++ [0]) = none) ∨
               (∃ eD f, s.err = some eD ∧
                  floatOfDecimalBytes (cStringDocSlice m doc start len ++ [0]) = some f ∧
                  t = s) ∨
               (∃ eF f, t = s.raise eF ∧
                  eF = ⟨.memory, "float", none, none⟩ ∧
                  floatOfDecimalBytes (cStringDocSlice m doc start len ++ [0]) = some f)))))) := by
  have hc := cStringSource_contract (A := A) (inline := inline) hA hwf hswf
    hdocW hread hnoalias hlen
  dsimp only at hc
  rcases hc with ⟨hnofault, hfail, hok⟩
  unfold NewFloatLexemeByteDenotes at hden
  rcases hden with
    ⟨mF, sF, inlineF, hscrFail, hres, hFm', hFs', hFinl', hFt⟩ |
    ⟨slot, scr1, m1, inline1, content, hscrOk, hcontent, hcontentAt, hcall,
      hscr', hm', hinline'⟩
  · obtain ⟨hmF, hsF, hinlF, hscrFailM, hwfF, hswfF⟩ :=
      hfail mF sF inlineF hscrFail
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
    have hcontentSlice : content = cStringDocSlice m doc start len ++ [0] := hcontent
    subst content
    unfold FloatLexemeByteCall at hcall
    rcases hcall with ⟨hpre, hcall⟩
    cases hf : floatOfDecimalBytes (cStringDocSlice m doc start len ++ [0]) with
    | some f =>
        simp only [hf] at hcall
        rcases hcall with hpreErr | hnormal
        · obtain ⟨out, tD, x, hstd, herr, htD, hres⟩ := hpreErr
          unfold stringToDouble at hstd
          obtain ⟨f', hfp, htDs⟩ := hstd
          unfold errOccurred at herr
          rcases herr with ⟨hts, hcases⟩
          rcases hcases with ⟨_, hborNull⟩ | ⟨e, hsErr, x', _⟩
          · cases hborNull
          · have hff : f = f' := by injection hfp
            subst f'
            have htEq : t = s := hts.trans htDs
            have hErr : s.err = some e := by
              rw [htDs] at hsErr
              exact hsErr
            have hms : Invocation.MultiSafe S t := by rw [htEq]; exact hs
            refine ⟨hms, hm1wf, hscr1wf, Or.inr ⟨slot, hcontentAt', ?_⟩⟩
            refine Or.inr ⟨hres, ?_, Or.inr (Or.inl ?_)⟩
            · rw [htEq]
            · exact ⟨e, f, hErr, rfl, htEq⟩
        · obtain ⟨out, tD, hstd, herrNull, hpreF, hff⟩ := hnormal
          unfold stringToDouble at hstd
          obtain ⟨f', hfp, htDs⟩ := hstd
          have hff : f = f' := by injection hfp
          subst f'
          subst tD
          rcases hff with hokF | herrF
          · obtain ⟨outF, o, hpostF, hres⟩ := hokF
            unfold floatFromDouble at hpostF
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
            have hchF : (PyObject.float f).children = [] := rfl
            have hdeF : (PyObject.float f).dictEntries = [] := by
              simp [PyObject.dictEntries]
            have hms := allocPost_multiSafe hs hpostAlloc' rfl hchF hdeF
              (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            refine ⟨hms, hm1wf, hscr1wf, Or.inr ⟨slot, hcontentAt', ?_⟩⟩
            refine Or.inl ⟨o, f, hres, rfl, htAlloc', ?_⟩
            rw [htAlloc']; rfl
          · obtain ⟨outF, eF, hpostF, heF, htF, hres⟩ := herrF
            have htEq : t = s.raise eF := htF
            have hms : Invocation.MultiSafe S t := by
              rw [htEq]
              apply Invocation.raise_multiSafe hs
              intro o ho
              rw [heF] at ho
              simp at ho
            refine ⟨hms, hm1wf, hscr1wf, Or.inr ⟨slot, hcontentAt', ?_⟩⟩
            refine Or.inr ⟨hres, ?_, Or.inr (Or.inr ?_)⟩
            · rw [htEq]; simp [Invocation.raise]
            · exact ⟨eF, f, htEq, heF, rfl⟩
    | none =>
        simp only [hf] at hcall
        obtain ⟨out, eD, tD, x, hstd, heD, herr, htD, hres⟩ := hcall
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
          refine ⟨hms, hm1wf, hscr1wf, Or.inr ⟨slot, hcontentAt', ?_⟩⟩
          refine Or.inr ⟨hres, ?_, Or.inl ?_⟩
          · rw [htEq]; simp [Invocation.raise]
          · exact ⟨eD, htEq, heD, rfl⟩
        · cases hsome

/-! ## `newUtf8String` prerequisite byte model -/

/-- The strengthened CPython `PyUnicode_FromStringAndSize` post over the
supplied byte oracle: success allocates a fresh string whose code points are
exactly the strict UTF-8 decoding of the `n` bytes at `p`; an invalid byte
sequence raises the decode error. -/
def UnicodeFromStringAndSizeBytes (E : Env) (oracle : ByteOracle)
    (s : Invocation) (p n : Int) (r : ApiResult) (t : Invocation) : Prop :=
  (unicodeFromStringAndSize E).pre s [.num p, .num n] ∧
  match PyStr.fromUtf8List (oracle.slice p n.toNat) with
  | some st =>
      ∃ o, r = .newRef o ∧ st.wellFormed ∧ st.scalarOnly ∧
        st.codePoints.length ≤ n.toNat ∧
        o ∉ s.heap.objects ∧ o ∉ s.owned ∧ o ∉ s.borrowed ∧
        t = s.alloc o (.str st)
  | none =>
      ∃ e, r = .null ∧ e = ⟨.value, "decode", none, none⟩ ∧ t = s.raise e

/-- The exact Unicode byte post refines the original CPython contract. -/
theorem unicodeFromStringAndSizeBytes_refines {E : Env} {oracle : ByteOracle}
    {s t : Invocation} {p n : Int} {r : ApiResult}
    (h : UnicodeFromStringAndSizeBytes E oracle s p n r t) :
    (∃ out, (unicodeFromStringAndSize E).postOk s [.num p, .num n] r out t) ∨
      (∃ out e, (unicodeFromStringAndSize E).postErr s [.num p, .num n]
        r out e t) := by
  unfold UnicodeFromStringAndSizeBytes at h
  rcases h with ⟨hpre, hbody⟩
  cases hdec : PyStr.fromUtf8List (oracle.slice p n.toNat) with
  | some st =>
      simp only [hdec] at hbody
      obtain ⟨o, hr, hwf, hscalar, hlen, -, -, -, ht⟩ := hbody
      left
      refine ⟨[], ?_⟩
      unfold unicodeFromStringAndSize
      dsimp only
      exact ⟨o, st, hr, hlen, hwf, hscalar, ht⟩
  | none =>
      simp only [hdec] at hbody
      obtain ⟨e, hr, he, ht⟩ := hbody
      right
      refine ⟨[], e, ?_⟩
      unfold unicodeFromStringAndSize
      dsimp only
      exact ⟨hr, rfl, he, by simpa [he] using ht⟩

/-- The exact byte denotation of `newUtf8String`. -/
def NewUtf8StringByteDenotes (E : Env) (oracle : ByteOracle)
    (s : Invocation) (p n : Int) (r : ApiResult) (t : Invocation) : Prop :=
  UnicodeFromStringAndSizeBytes E oracle s p n r t

theorem newUtf8String_byte_contract {S : Singletons} {E : Env}
    {oracle : ByteOracle} {s t : Invocation} {p n : Int}
    {r : ApiResult}
    (hs : Invocation.MultiSafe S s)
    (hden : NewUtf8StringByteDenotes E oracle s p n r t) :
    Invocation.MultiSafe S t ∧
      ((∃ o st, r = .newRef o ∧
          PyStr.fromUtf8List (oracle.slice p n.toNat) = some st ∧
          st.wellFormed ∧ st.scalarOnly ∧ st.codePoints.length ≤ n.toNat ∧
          t = s.alloc o (.str st)) ∨
       (r = .null ∧ ∃ e, e = ⟨.value, "decode", none, none⟩ ∧
          t = s.raise e)) := by
  unfold NewUtf8StringByteDenotes UnicodeFromStringAndSizeBytes at hden
  rcases hden with ⟨hpre, hbody⟩
  cases hdec : PyStr.fromUtf8List (oracle.slice p n.toNat) with
  | some st =>
      simp only [hdec] at hbody
      obtain ⟨o, hr, hwf, hscalar, hlen, hfHeap, hfOwned, hfBor, ht⟩ := hbody
      have hpost : AllocPost s (.str st) r t :=
        ⟨o, hr, hfHeap, hfOwned, hfBor, ht⟩
      have hms := allocPost_multiSafe hs hpost hwf rfl rfl
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      refine ⟨hms, Or.inl ?_⟩
      exact ⟨o, st, hr, rfl, hwf, hscalar, hlen, ht⟩
  | none =>
      simp only [hdec] at hbody
      obtain ⟨e, hr, he, ht⟩ := hbody
      have hms := (raise_multiSafe_error_contract (cls := .value)
        (name := "decode") hs (r := .null) rfl he ht).1
      refine ⟨hms, Or.inr ?_⟩
      exact ⟨hr, e, he, ht⟩

/-! ## Non-vacuity witnesses -/

/-- A byte oracle reading a fixed byte list at every pointer. -/
def fixedBytesOracle (bytes : List UInt8) : ByteOracle :=
  { read := fun _ i => bytes.getD i 0 }

theorem witness_newBigInt_bytes :
    parseDecimalLong ([0x31, 0x32, 0x33] ++ [0]) = .ok 123 ∧
      (fixedBytesOracle [0x31, 0x32, 0x33]).slice 1 4 =
        [0x31, 0x32, 0x33, 0] := by
  constructor
  · decide
  · decide

theorem witness_newUtf8String_ascii :
    (fixedBytesOracle [0x61, 0x62, 0x63]).slice 1 3 = [0x61, 0x62, 0x63] ∧
      PyStr.fromUtf8List [0x61, 0x62, 0x63] =
        some ⟨.ascii, [0x61, 0x62, 0x63]⟩ := by
  constructor
  · decide
  · have h : PyJson.utf8DecodeList [0x61, 0x62, 0x63] =
        some [0x61, 0x62, 0x63] := by decide
    simp [PyStr.fromUtf8List, h, PyStr.fromCodePoints, maxCodePoint,
      strKindForMax]

theorem witness_newUtf8String_invalid :
    (fixedBytesOracle [0xFF]).slice 1 1 = [0xFF] ∧
      PyStr.fromUtf8List [0xFF] = none := by
  constructor
  · decide
  · have h : PyJson.utf8DecodeList [0xFF] = none := by decide
    simp [PyStr.fromUtf8List, h]

private theorem sampleSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private def sampleNoErrLocal : Invocation := { sampleInvocation with err := none }

private theorem sampleSafeNoErr :
    Invocation.MultiSafe sampleSingletons sampleNoErrLocal :=
  (by decide : Invocation.Safe sampleSingletons sampleNoErrLocal).toMultiSafe

private def byteContent123 : List UInt8 := [0x31, 0x32, 0x33, 0]

theorem witness_longFromStringByteCall_invalid :
    parseDecimalLong [0] = .invalid ∧
      LongFromStringByteCall pinnedEnv sampleInvocation none [0]
        (.error .pyError)
        (sampleInvocation.raise ⟨.value, "invalid", none, none⟩) := by
  constructor
  · decide
  · unfold LongFromStringByteCall
    refine ⟨?_, ?_⟩
    · unfold longFromString
      dsimp only
      decide
    · simp only [show parseDecimalLong [0] = .invalid by decide]
      refine ⟨trivial, ?_⟩
      exact ⟨⟨.value, "invalid", none, none⟩, rfl, rfl⟩

theorem witness_floatLexemeByteCall_invalid :
    floatOfDecimalBytes [0] = none ∧
      FloatLexemeByteCall pinnedEnv sampleInvocation none [0]
        (.error .pyError)
        (sampleInvocation.raise ⟨.value, "invalid", none, none⟩) := by
  constructor
  · simp [floatOfDecimalBytes, parseDecimalFloatList, cStringBytes, takeDigits,
      takeDigitsAux]
  · unfold FloatLexemeByteCall
    refine ⟨?_, ?_⟩
    · unfold stringToDouble
      dsimp only
      decide
    · simp only [show floatOfDecimalBytes [0] = none by
        simp [floatOfDecimalBytes, parseDecimalFloatList, cStringBytes,
          takeDigits, takeDigitsAux]]
      refine ⟨[], ⟨.value, "invalid", none, none⟩,
        sampleInvocation.raise ⟨.value, "invalid", none, none⟩, 9, ?_, ?_, ?_, ?_, ?_⟩
      · unfold stringToDouble
        dsimp only
        exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · trivial
      · unfold errOccurred
        dsimp only
        exact ⟨rfl, Or.inr ⟨⟨.value, "invalid", none, none⟩, rfl, 9, rfl⟩⟩
      · trivial
      · trivial

theorem witness_newBigInt_byte_call :
    parseDecimalLong byteContent123 = .ok 123 ∧
      LongFromStringByteCall pinnedEnv sampleInvocation none byteContent123
        (.ok 9) (sampleInvocation.alloc 9 (.int (PyLong.ofInt 123))) := by
  constructor
  · decide
  · unfold LongFromStringByteCall
    have hparse : parseDecimalLong byteContent123 = .ok 123 := by decide
    dsimp only
    refine ⟨?_, ?_⟩
    · unfold longFromString
      dsimp only
      decide
    · simp only [hparse]
      refine ⟨[], 9, PyLong.ofInt 123, ?_, rfl,
        PyLong.ofInt_wellFormed 123, rfl, rfl⟩
      unfold longFromString
      dsimp only
      exact ⟨9, PyLong.ofInt 123, rfl, PyLong.ofInt_wellFormed 123,
        by decide, by decide, by decide, rfl⟩

theorem witness_newFloatLexeme_byte_call :
    ∃ f : Float,
      floatOfDecimalBytes byteContent123 = some f ∧
        FloatLexemeByteCall pinnedEnv sampleNoErrLocal none byteContent123
          (.ok 9) (sampleNoErrLocal.alloc 9 (.float f)) := by
  have hfEx : ∃ f : Float, floatOfDecimalBytes byteContent123 = some f := by
    refine ⟨Float.ofModel (Float.Model.ofScientific 123 0), ?_⟩
    simp [floatOfDecimalBytes, cStringBytes, byteContent123,
      parseDecimalFloatList, takeDigits, takeDigitsAux]
  obtain ⟨f, hf⟩ := hfEx
  refine ⟨f, hf, ?_⟩
  unfold FloatLexemeByteCall
  dsimp only
  simp only [hf]
  refine ⟨?_, Or.inr ?_⟩
  · unfold stringToDouble
    dsimp only
    decide
  · refine ⟨[], sampleNoErrLocal, ?_, ?_, ?_, Or.inl ?_⟩
    · unfold stringToDouble
      dsimp only
      exact ⟨f, rfl, rfl⟩
    · unfold errOccurred
      dsimp only
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · unfold floatFromDouble
      dsimp only
      exact floatBitsInt_range f
    · refine ⟨[], 9, ?_, rfl⟩
      refine ⟨?_, rfl⟩
      rw [float_ofBits_floatBitsInt f]
      exact ⟨9, rfl, by decide, by decide, by decide, rfl⟩

theorem witness_newUtf8String_byte_decode_error {E : Env} :
    let oracle := fixedBytesOracle [0xFF]
    let t := sampleInvocation.raise ⟨.value, "decode", none, none⟩
    NewUtf8StringByteDenotes E oracle sampleInvocation 1 1 .null t ∧
      Invocation.MultiSafe sampleSingletons t := by
  dsimp only
  have hfrom : PyStr.fromUtf8List ((fixedBytesOracle [0xFF]).slice 1 1) = none := by
    have h : PyJson.utf8DecodeList [0xFF] = none := by decide
    simp [fixedBytesOracle, ByteOracle.slice, PyStr.fromUtf8List, h]
  have hden : NewUtf8StringByteDenotes E (fixedBytesOracle [0xFF])
      sampleInvocation 1 1 .null
      (sampleInvocation.raise ⟨.value, "decode", none, none⟩) := by
    unfold NewUtf8StringByteDenotes UnicodeFromStringAndSizeBytes
    refine ⟨by unfold unicodeFromStringAndSize; dsimp only; decide, ?_⟩
    simp only [hfrom]
    refine ⟨⟨.value, "decode", none, none⟩, ?_, ?_, ?_⟩
    · trivial
    · rfl
    · rfl
  have hc := newUtf8String_byte_contract (S := sampleSingletons)
    (E := E) (oracle := fixedBytesOracle [0xFF])
    (s := sampleInvocation) (p := 1) (n := 1) (r := .null)
    (t := sampleInvocation.raise ⟨.value, "decode", none, none⟩)
    sampleSafe hden
  exact ⟨hden, hc.1⟩

theorem witness_newUtf8String_byte_denotation {S : Singletons} {E : Env}
    (hs : Invocation.MultiSafe S sampleInvocation) :
    let oracle := fixedBytesOracle [0x61, 0x62, 0x63]
    let st : PyStr := ⟨.ascii, [0x61, 0x62, 0x63]⟩
    NewUtf8StringByteDenotes E oracle sampleInvocation 1 3 (.newRef 9)
        (sampleInvocation.alloc 9 (.str st)) ∧
      PyStr.fromUtf8List (oracle.slice 1 3) = some st ∧
      st.wellFormed ∧ st.scalarOnly ∧ st.codePoints.length ≤ 3 := by
  dsimp only
  let oracle := fixedBytesOracle [0x61, 0x62, 0x63]
  let st : PyStr := ⟨.ascii, [0x61, 0x62, 0x63]⟩
  have hslice : oracle.slice 1 3 = [0x61, 0x62, 0x63] := by
    decide
  have hfrom : PyStr.fromUtf8List (oracle.slice 1 3) = some st := by
    rw [hslice]
    have hdec : PyJson.utf8DecodeList [0x61, 0x62, 0x63] =
        some [0x61, 0x62, 0x63] := by decide
    simp [PyStr.fromUtf8List, hdec, st, PyStr.fromCodePoints, maxCodePoint,
      strKindForMax]
  have hpre : (unicodeFromStringAndSize E).pre sampleInvocation [.num 1, .num 3] := by
    unfold unicodeFromStringAndSize
    dsimp only
    decide
  have hden : NewUtf8StringByteDenotes E oracle sampleInvocation 1 3 (.newRef 9)
      (sampleInvocation.alloc 9 (.str st)) := by
    unfold NewUtf8StringByteDenotes UnicodeFromStringAndSizeBytes
    refine ⟨hpre, ?_⟩
    simp only [hfrom]
    refine ⟨9, rfl, by decide, by decide, by decide,
      by decide, by decide, by decide, rfl⟩
  refine ⟨hden, hfrom, by decide, by decide, by decide⟩

#print axioms longFromStringByteCall_refines
#print axioms floatLexemeByteCall_refines
#print axioms unicodeFromStringAndSizeBytes_refines
#print axioms newBigInt_byte_contract
#print axioms newFloatLexeme_byte_contract
#print axioms newUtf8String_byte_contract
#print axioms witness_newBigInt_bytes
#print axioms witness_newBigInt_byte_call
#print axioms witness_longFromStringByteCall_invalid
#print axioms witness_newFloatLexeme_byte_call
#print axioms witness_floatLexemeByteCall_invalid
#print axioms witness_newUtf8String_byte_denotation
#print axioms witness_newUtf8String_byte_decode_error

end Zjson.MemoryBridge
