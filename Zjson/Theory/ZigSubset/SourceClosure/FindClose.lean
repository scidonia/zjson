/-
Source-encoded shipped `Parser.findClose` slice
(`python/src/zigolean_fused_ext.zig:475-521`).

The slice's exact source text and digest are pinned in `Encoded.lean`
(`findCloseFusedSourceText`), and the build-time `#guard` below checks that the
measured extended parser and source encoder produce the recorded Z0 program.
The body scans the 32-byte block mask, clears consumed special positions,
loads the next block through `specialMask`, and delegates a short tail to
`Parser.tailClose`. The slice is source-pinned and encoded to Z0 here, and its
full source denotation `findClose_program_denotation` is proved here over
every valid starting block/position state; the `Parser.findClose` wall row has
been removed from `SourceParser.lean`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.ParserHeap
import Zjson.Theory.ZigSubset.SourceClosure.SpecialMask
import Zjson.Theory.ZigSubset.SourceClosure.TailClose

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.SourceClosure
open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model

private abbrev fcSpan : Span := scSpan

def findCloseCtx : EncCtx :=
  { tables := [],
    types := [("Parser", parserTy), ("Refusal", refusalTy),
      ("ScanError", scanErrorTy)],
    globals := tailCloseGlobals,
    errorNames := errorNameTable,
    errorSets :=
      [("ScanError", errorNameTable),
       ("Fail", [("PyError", 0), ("NoMemory", 1), ("BadTape", 2)])],
    layout := parserErrorLayout,
    baseFuncs := [failFunc, tailCloseFunc, specialMaskId2Func],
    funcSigs :=
      [("tailClose", 1, [parserPtrTy, Ty.u64], tailCloseRetTy),
       ("specialMask", 2, [.vector 32 Ty.u8], Ty.u32)],
    spans := { fnSpan := fcSpan, paramSpan := fcSpan, exprSpan := fcSpan,
               topExprSpan := fcSpan, stmtSpan := fcSpan, blockSpan := fcSpan } }

private def fcParserTy : Ty :=
  Ty.ptr false (Ty.strct "Parser" false
    [("doc", Ty.manyPtr true (Ty.int false 8)),
     ("n", Ty.int false 64), ("i", Ty.int false 64),
     ("snk", Ty.ptr false (Ty.opaque)), ("saw_high", Ty.bool),
     ("refusal",
       Ty.strct "Refusal" false
         [("reason", Ty.int true 32), ("offset", Ty.int false 64),
          ("depth", Ty.bool)]),
     ("cache_on", Ty.bool)])

def findCloseFunc : Func :=
  { span := fcSpan,
    id := 3,
    params :=
      [{ span := fcSpan, id := 0, ty := fcParserTy },
       { span := fcSpan, id := 1, ty := Ty.int false 64 },
       { span := fcSpan, id := 2, ty := Ty.int false 32 },
       { span := fcSpan, id := 3, ty := Ty.int false 64 }],
    ret := Ty.errorUnion [0, 1, 2, 3] (Ty.int false 64),
    body := Stmt.decl fcSpan (Zjson.Core.Mutability.const) 4
      (Ty.manyPtr true (Ty.int false 8))
      (Expr.field fcSpan (Ty.manyPtr true (Ty.int false 8))
        (Expr.local fcSpan 0 fcParserTy) "doc")
      (Stmt.decl fcSpan (Zjson.Core.Mutability.const) 5 (Ty.int false 64)
        (Expr.field fcSpan (Ty.int false 64)
          (Expr.local fcSpan 0 fcParserTy) "n")
        (Stmt.decl fcSpan (Zjson.Core.Mutability.var) 6 (Ty.int false 64)
          (Expr.local fcSpan 1 (Ty.int false 64))
          (Stmt.decl fcSpan (Zjson.Core.Mutability.var) 7 (Ty.int false 32)
            (Expr.local fcSpan 2 (Ty.int false 32))
            (Stmt.decl fcSpan (Zjson.Core.Mutability.var) 8 (Ty.int false 64)
              (Expr.local fcSpan 3 (Ty.int false 64))
              (Stmt.seq fcSpan
                (Stmt.while fcSpan (Expr.boolLit fcSpan true) none
                  (Stmt.decl fcSpan (Zjson.Core.Mutability.const) 9 (Ty.int false 8)
                    (Expr.index fcSpan (Ty.int false 8)
                      (Expr.local fcSpan 4 (Ty.manyPtr true (Ty.int false 8)))
                      (Expr.cast fcSpan (CastKind.intCast) (Ty.int false 64)
                        (Expr.local fcSpan 8 (Ty.int false 64))))
                    (Stmt.seq fcSpan
                      (Stmt.ite fcSpan
                        (Expr.binop fcSpan Ty.bool (BinOp.eq)
                          (Expr.local fcSpan 9 (Ty.int false 8))
                          (Expr.intLit fcSpan (Ty.int false 8) 34))
                        (Stmt.ret fcSpan (Expr.local fcSpan 8 (Ty.int false 64)))
                        (Stmt.skip fcSpan))
                      (Stmt.decl fcSpan (Zjson.Core.Mutability.var) 10 Ty.bool
                        (Expr.boolLit fcSpan false)
                        (Stmt.seq fcSpan
                          (Stmt.ite fcSpan
                            (Expr.binop fcSpan Ty.bool (BinOp.eq)
                              (Expr.local fcSpan 9 (Ty.int false 8))
                              (Expr.intLit fcSpan (Ty.int false 8) 92))
                            (Stmt.decl fcSpan (Zjson.Core.Mutability.const) 11
                              (Ty.int false 64)
                              (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                (Expr.local fcSpan 8 (Ty.int false 64))
                                (Expr.intLit fcSpan (Ty.int false 64) 2))
                              (Stmt.seq fcSpan
                                (Stmt.ite fcSpan
                                  (Expr.binop fcSpan Ty.bool (BinOp.ge)
                                    (Expr.local fcSpan 11 (Ty.int false 64))
                                    (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                      (Expr.local fcSpan 6 (Ty.int false 64))
                                      (Expr.intLit fcSpan (Ty.int false 64) 32)))
                                  (Stmt.seq fcSpan
                                    (Stmt.assign fcSpan 6
                                      (Expr.local fcSpan 11 (Ty.int false 64)))
                                    (Stmt.seq fcSpan
                                      (Stmt.assign fcSpan 10 (Expr.boolLit fcSpan true))
                                      (Stmt.skip fcSpan)))
                                  (Stmt.decl fcSpan (Zjson.Core.Mutability.const) 12
                                    (Ty.int false 5)
                                    (Expr.cast fcSpan (CastKind.intCast) (Ty.int false 5)
                                      (Expr.binop fcSpan (Ty.int false 64) (BinOp.sub)
                                        (Expr.local fcSpan 11 (Ty.int false 64))
                                        (Expr.local fcSpan 6 (Ty.int false 64))))
                                    (Stmt.seq fcSpan
                                      (Stmt.assign fcSpan 7
                                        (Expr.binop fcSpan (Ty.int false 32) (BinOp.bitAnd)
                                          (Expr.local fcSpan 7 (Ty.int false 32))
                                          (Expr.unop fcSpan (Ty.int false 32) (UnOp.bitNot)
                                            (Expr.binop fcSpan (Ty.int false 32) (BinOp.sub)
                                              (Expr.binop fcSpan (Ty.int false 32) (BinOp.shl)
                                                (Expr.cast fcSpan (CastKind.ascribe)
                                                  (Ty.int false 32)
                                                  (Expr.intLit fcSpan (Ty.int false 32) 1))
                                                (Expr.cast fcSpan (CastKind.ascribe)
                                                  (Ty.int false 32)
                                                  (Expr.local fcSpan 12 (Ty.int false 5))))
                                              (Expr.intLit fcSpan (Ty.int false 32) 1)))))
                                      (Stmt.skip fcSpan))))
                                (Stmt.skip fcSpan)))
                            (Stmt.seq fcSpan
                              (Stmt.assign fcSpan 7
                                (Expr.binop fcSpan (Ty.int false 32) (BinOp.bitAnd)
                                  (Expr.local fcSpan 7 (Ty.int false 32))
                                  (Expr.binop fcSpan (Ty.int false 32) (BinOp.sub)
                                    (Expr.local fcSpan 7 (Ty.int false 32))
                                    (Expr.intLit fcSpan (Ty.int false 32) 1))))
                              (Stmt.skip fcSpan)))
                          (Stmt.seq fcSpan
                            (Stmt.ite fcSpan
                              (Expr.binop fcSpan Ty.bool (BinOp.and)
                                (Expr.unop fcSpan Ty.bool (UnOp.not)
                                  (Expr.local fcSpan 10 Ty.bool))
                                (Expr.binop fcSpan Ty.bool (BinOp.ne)
                                  (Expr.local fcSpan 7 (Ty.int false 32))
                                  (Expr.intLit fcSpan (Ty.int false 32) 0)))
                              (Stmt.seq fcSpan
                                (Stmt.assign fcSpan 8
                                  (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                    (Expr.local fcSpan 6 (Ty.int false 64))
                                    (Expr.cast fcSpan (CastKind.ascribe)
                                      (Ty.int false 64)
                                      (Expr.builtin fcSpan (Ty.int false 32) (Builtin.ctz)
                                        [Expr.local fcSpan 7 (Ty.int false 32)]))))
                                (Stmt.cont fcSpan))
                              (Stmt.skip fcSpan))
                            (Stmt.seq fcSpan
                              (Stmt.ite fcSpan
                                (Expr.local fcSpan 10 Ty.bool)
                                (Stmt.seq fcSpan
                                  (Stmt.ite fcSpan
                                    (Expr.binop fcSpan Ty.bool (BinOp.gt)
                                      (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                        (Expr.local fcSpan 6 (Ty.int false 64))
                                        (Expr.intLit fcSpan (Ty.int false 64) 32))
                                      (Expr.local fcSpan 5 (Ty.int false 64)))
                                    (Stmt.ret fcSpan
                                      (Expr.call fcSpan 1
                                        (Ty.errorUnion [0, 1, 2, 3] (Ty.int false 64))
                                        [Expr.local fcSpan 0 fcParserTy,
                                         Expr.local fcSpan 6 (Ty.int false 64)]))
                                    (Stmt.skip fcSpan))
                                  (Stmt.skip fcSpan))
                                (Stmt.seq fcSpan
                                  (Stmt.assign fcSpan 6
                                    (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                      (Expr.local fcSpan 6 (Ty.int false 64))
                                      (Expr.intLit fcSpan (Ty.int false 64) 32)))
                                  (Stmt.seq fcSpan
                                    (Stmt.ite fcSpan
                                      (Expr.binop fcSpan Ty.bool (BinOp.gt)
                                        (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                          (Expr.local fcSpan 6 (Ty.int false 64))
                                          (Expr.intLit fcSpan (Ty.int false 64) 32))
                                        (Expr.local fcSpan 5 (Ty.int false 64)))
                                      (Stmt.ret fcSpan
                                        (Expr.call fcSpan 1
                                          (Ty.errorUnion [0, 1, 2, 3] (Ty.int false 64))
                                          [Expr.local fcSpan 0 fcParserTy,
                                           Expr.local fcSpan 6 (Ty.int false 64)]))
                                      (Stmt.skip fcSpan))
                                    (Stmt.skip fcSpan))))
                              (Stmt.decl fcSpan (Zjson.Core.Mutability.const) 11
                                  (Ty.manyPtr true (Ty.int false 8))
                                  (Expr.binop fcSpan (Ty.manyPtr true (Ty.int false 8))
                                    (BinOp.add)
                                    (Expr.local fcSpan 4 (Ty.manyPtr true (Ty.int false 8)))
                                    (Expr.cast fcSpan (CastKind.ascribe) (Ty.int false 64)
                                      (Expr.cast fcSpan (CastKind.intCast)
                                        (Ty.int false 64)
                                        (Expr.local fcSpan 6 (Ty.int false 64)))))
                                  (Stmt.seq fcSpan
                                    (Stmt.assign fcSpan 7
                                      (Expr.call fcSpan 2 (Ty.int false 32)
                                        [Expr.deref fcSpan
                                          (Ty.vector 32 (Ty.int false 8))
                                          (Expr.cast fcSpan (CastKind.ascribe)
                                            (Ty.ptr true (Ty.vector 32 (Ty.int false 8)))
                                            (Expr.cast fcSpan (CastKind.ptrCast)
                                              (Ty.ptr true (Ty.vector 32 (Ty.int false 8)))
                                              (Expr.local fcSpan 11
                                                (Ty.manyPtr true (Ty.int false 8)))))]))
                                    (Stmt.seq fcSpan
                                      (Stmt.while fcSpan
                                        (Expr.binop fcSpan Ty.bool (BinOp.eq)
                                          (Expr.local fcSpan 7 (Ty.int false 32))
                                          (Expr.intLit fcSpan (Ty.int false 32) 0))
                                        none
                                        (Stmt.seq fcSpan
                                          (Stmt.assign fcSpan 6
                                            (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                              (Expr.local fcSpan 6 (Ty.int false 64))
                                              (Expr.intLit fcSpan (Ty.int false 64) 32)))
                                          (Stmt.seq fcSpan
                                            (Stmt.ite fcSpan
                                              (Expr.binop fcSpan Ty.bool (BinOp.gt)
                                                (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                                  (Expr.local fcSpan 6 (Ty.int false 64))
                                                  (Expr.intLit fcSpan (Ty.int false 64) 32))
                                                (Expr.local fcSpan 5 (Ty.int false 64)))
                                              (Stmt.ret fcSpan
                                                (Expr.call fcSpan 1
                                                  (Ty.errorUnion [0, 1, 2, 3]
                                                    (Ty.int false 64))
                                                  [Expr.local fcSpan 0 fcParserTy,
                                                   Expr.local fcSpan 6 (Ty.int false 64)]))
                                              (Stmt.skip fcSpan))
                                            (Stmt.decl fcSpan
                                              (Zjson.Core.Mutability.const) 12
                                              (Ty.manyPtr true (Ty.int false 8))
                                              (Expr.binop fcSpan
                                                (Ty.manyPtr true (Ty.int false 8))
                                                (BinOp.add)
                                                (Expr.local fcSpan 4
                                                  (Ty.manyPtr true (Ty.int false 8)))
                                                (Expr.cast fcSpan (CastKind.ascribe)
                                                  (Ty.int false 64)
                                                  (Expr.cast fcSpan (CastKind.intCast)
                                                    (Ty.int false 64)
                                                    (Expr.local fcSpan 6
                                                      (Ty.int false 64)))))
                                              (Stmt.seq fcSpan
                                                (Stmt.assign fcSpan 7
                                                  (Expr.call fcSpan 2 (Ty.int false 32)
                                                    [Expr.deref fcSpan
                                                      (Ty.vector 32 (Ty.int false 8))
                                                      (Expr.cast fcSpan (CastKind.ascribe)
                                                        (Ty.ptr true
                                                          (Ty.vector 32 (Ty.int false 8)))
                                                        (Expr.cast fcSpan (CastKind.ptrCast)
                                                          (Ty.ptr true
                                                            (Ty.vector 32 (Ty.int false 8)))
                                                          (Expr.local fcSpan 12
                                                            (Ty.manyPtr true
                                                              (Ty.int false 8)))))]))
                                                (Stmt.skip fcSpan))))))
                                      (Stmt.seq fcSpan
                                        (Stmt.assign fcSpan 8
                                          (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                            (Expr.local fcSpan 6 (Ty.int false 64))
                                            (Expr.cast fcSpan (CastKind.ascribe)
                                              (Ty.int false 64)
                                              (Expr.builtin fcSpan (Ty.int false 32)
                                                (Builtin.ctz)
                                                [Expr.local fcSpan 7 (Ty.int false 32)]))))
                                        (Stmt.skip fcSpan))))))))))))
                (Stmt.skip fcSpan)))))) }

def findCloseProgram : Program :=
  { funcs := [failFunc, tailCloseFunc, specialMaskId2Func, findCloseFunc],
    externs := [], asserts := [], entry := 3,
    layout := parserErrorLayout,
    globals := tailCloseGlobals,
    tables := [] }

#guard (match encodeSourceExt? findCloseCtx findCloseFusedSourceText with
  | some p =>
      p.funcs == findCloseProgram.funcs &&
      p.entry == findCloseProgram.entry &&
      p.layout == findCloseProgram.layout &&
      p.globals == findCloseProgram.globals &&
      p.externs == findCloseProgram.externs &&
      p.tables == findCloseProgram.tables &&
      p.asserts.isEmpty
  | none => false)

/-! ## Source model -/

/-- The observable model of the shipped `findClose` slice: from a valid scan
state (block base `base0`, block mask `mask0`, and current special-byte position
`pos0`), the result is the first unescaped closing quote at or after `pos0`, or
`none` when the document ends first. All three source-level scan parameters are
retained in the signature; the denotation theorem proves the block-mask loop
returns this result on every valid starting state. -/
def findCloseModel (pbytes : Nat → UInt8) (n base0 mask0 pos0 : Nat) : Option Nat :=
  tailCloseModel pbytes n pos0

/-- A generous fuel bound for the block-mask scan. -/
def findCloseFuel (n : Nat) : Nat := 1024 * (n + 4)

/-- The special-byte mask of the 32-byte block starting at `base`. -/
def fcBlockMask (pbytes : Nat → UInt8) (base : Nat) : Nat :=
  specialMaskModel (fun i => pbytes (base + i))

/-- The 32-bit mask retaining bits at offsets at least `off`. -/
def fcKeepFrom (off : Nat) : Nat := 2 ^ 32 - 2 ^ off

private def docTy : Ty := .manyPtr true Ty.u8
private def baseVal (base : Nat) : Val := .scalar (.int false 64 base)
private def maskVal (mask : Nat) : Val := .scalar (.int false 32 mask)
private def posVal (pos : Nat) : Val := .scalar (.int false 64 pos)
private def nVal (n : Nat) : Val := .scalar (.int false 64 n)

private def fcSelfVal : Val := .singlePtr parserPtr parserTy
private def fcBase0Val (base0 : Nat) : Val := .scalar (.int false 64 base0)
private def fcMask0Val (mask0 : Nat) : Val := .scalar (.int false 32 mask0)
private def fcPos0Val (pos0 : Nat) : Val := .scalar (.int false 64 pos0)

private def fcBaseEnv (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat) :
    Env :=
  [⟨8, posVal pos, .var⟩,
   ⟨7, maskVal mask, .var⟩,
   ⟨6, baseVal base, .var⟩,
   ⟨5, nVal n, .const⟩,
   ⟨4, docVal, .const⟩,
   ⟨0, fcSelfVal, .const⟩,
   ⟨1, fcBase0Val base0, .const⟩,
   ⟨2, fcMask0Val mask0, .const⟩,
   ⟨3, fcPos0Val pos0, .const⟩]

private def fcState (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) : State :=
  { initialState with heap := parserDocHeap pbytes n i0, env := extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos }

private def fcExtraOk (extra : Env) : Prop :=
  ∀ b ∈ extra, 9 ≤ b.id

private theorem lookup_append (a b : Env) (x : LocalId) :
    Env.lookup (a ++ b) x =
      match Env.lookup a x with
      | some v => some v
      | none => Env.lookup b x := by
  induction a with
  | nil => simp [Env.lookup]
  | cons h t ih =>
      simp only [List.cons_append, Env.lookup]
      by_cases hx : h.id = x
      · simp [hx]
      · simp [hx, ih]

private theorem env_assign_append_none (a b : Env) (x : LocalId) (v : Val)
    (h : Env.lookup a x = none) :
    Env.assign? (a ++ b) x v =
      match Env.assign? b x v with
      | .ok b' => .ok (a ++ b')
      | .error e => .error e := by
  induction a with
  | nil =>
      simp only [List.nil_append]
      cases Env.assign? b x v <;> rfl
  | cons hd tl ih =>
      have hne : hd.id ≠ x := by
        intro heq
        simp [Env.lookup, heq] at h
      have htl : Env.lookup tl x = none := by
        simpa [Env.lookup, hne] using h
      rw [List.cons_append, Env.assign?, if_neg hne]
      rw [ih htl]
      cases Env.assign? b x v with
      | ok bs' => simp
      | error e => simp

private theorem fcExtra_none (extra : Env) (h : fcExtraOk extra)
    (x : LocalId) (hx : x < 9) : Env.lookup extra x = none := by
  induction extra with
  | nil => rfl
  | cons b rest ih =>
      have hb : 9 ≤ b.id := h b (by simp)
      have hrest : fcExtraOk rest := fun d hd => h d (by simp [hd])
      have hne : b.id ≠ x := by
        intro heq
        have hlt : x < b.id := Nat.lt_of_lt_of_le hx hb
        rw [heq] at hlt
        exact Nat.lt_irrefl x hlt
      simp [Env.lookup, hne, ih hrest]

private theorem env_assign_append_some (a b : Env) (x : LocalId) (v : Val) (bnd : Binding)
    (h : Env.lookup a x = some bnd) :
    Env.assign? (a ++ b) x v =
      match Env.assign? a x v with
      | .ok a' => .ok (a' ++ b)
      | .error e => .error e := by
  induction a with
  | nil => simp [Env.lookup] at h
  | cons hd tl ih =>
      by_cases hx : hd.id = x
      · by_cases hm : hd.«mut» = .var <;>
          simp [List.cons_append, Env.assign?, hx, hm]
      · have hrest : Env.lookup tl x = some bnd := by
          simpa [Env.lookup, hx] using h
        have hlhs : Env.assign? (hd :: (tl ++ b)) x v =
            match Env.assign? (tl ++ b) x v with
            | .ok bs' => .ok (hd :: bs')
            | .error e => .error e := by
          simp only [Env.assign?]
          rw [if_neg hx]
          cases Env.assign? (tl ++ b) x v <;> rfl
        have hrhs : Env.assign? (hd :: tl) x v =
            match Env.assign? tl x v with
            | .ok bs' => .ok (hd :: bs')
            | .error e => .error e := by
          simp only [Env.assign?]
          rw [if_neg hx]
          cases Env.assign? tl x v <;> rfl
        rw [List.cons_append, hlhs, hrhs, ih hrest]
        cases Env.assign? tl x v with
        | ok a' => simp
        | error e => simp

private theorem fcEnv_assign_extra (extra : Env) (x : LocalId) (v : Val) (bnd : Binding)
    (h : Env.lookup extra x = some bnd) (hm : bnd.«mut» = .var)
    (hok : fcExtraOk extra) :
    ∃ extra', Env.assign? extra x v = .ok extra' ∧
      Env.lookup extra' x = some ⟨x, v, .var⟩ ∧ fcExtraOk extra' := by
  induction extra with
  | nil => simp [Env.lookup] at h
  | cons hd tl ih =>
      by_cases hx : hd.id = x
      · have hbnd : bnd = hd := by
          simpa [Env.lookup, hx] using h.symm
        have hmhd : hd.«mut» = .var := by
          rw [← hbnd]; exact hm
        refine ⟨{ hd with val := v } :: tl, ?_, ?_, ?_⟩
        · simp [Env.assign?, hx, hmhd]
        · simp [Env.lookup, hx, hmhd]
        · intro b hb
          simp only [List.mem_cons] at hb
          cases hb with
          | inl heq =>
              subst heq
              simpa using hok hd (by simp)
          | inr hin =>
              exact hok b (by simp [hin])
      · have hrest : Env.lookup tl x = some bnd := by
          simpa [Env.lookup, hx] using h
        have hoktail : fcExtraOk tl := fun b hb => hok b (by simp [hb])
        obtain ⟨tl', hassign, hlook, hok'⟩ := ih hrest hoktail
        refine ⟨hd :: tl', ?_, ?_, ?_⟩
        · simp [Env.assign?, hx, hassign]
        · simp [Env.lookup, hx, hlook]
        · intro b hb
          simp only [List.mem_cons] at hb
          cases hb with
          | inl heq =>
              subst heq
              exact hok b (by simp)
          | inr hin =>
              exact hok' b hin

private theorem fcExtraOk_cons {id : LocalId} {v : Val} {m : Mutability}
    {extra : Env} (h : fcExtraOk extra) (hid : 9 ≤ id) :
    fcExtraOk (⟨id, v, m⟩ :: extra) := by
  intro b hb
  simp only [List.mem_cons] at hb
  cases hb with
  | inl heq => subst heq; exact hid
  | inr hin => exact h b hin

private theorem fcEnv_lookup_base (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra)
    (x : LocalId) (hx : x < 9) :
    Env.lookup (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) x =
      Env.lookup (fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) x := by
  rw [lookup_append, fcExtra_none extra h x hx]

private theorem fcEnv_lookup0 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 0 =
      some ⟨0, fcSelfVal, .const⟩ := by
  rw [fcEnv_lookup_base pbytes n i0 base0 mask0 pos0 base mask pos extra h 0 (by decide)]
  simp [fcBaseEnv, Env.lookup]

private theorem fcEnv_lookup4 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 4 =
      some ⟨4, docVal, .const⟩ := by
  rw [fcEnv_lookup_base pbytes n i0 base0 mask0 pos0 base mask pos extra h 4 (by decide)]
  simp [fcBaseEnv, Env.lookup]

private theorem fcEnv_lookup5 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 5 =
      some ⟨5, nVal n, .const⟩ := by
  rw [fcEnv_lookup_base pbytes n i0 base0 mask0 pos0 base mask pos extra h 5 (by decide)]
  simp [fcBaseEnv, Env.lookup]

private theorem fcEnv_lookup6 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 6 =
      some ⟨6, baseVal base, .var⟩ := by
  rw [fcEnv_lookup_base pbytes n i0 base0 mask0 pos0 base mask pos extra h 6 (by decide)]
  simp [fcBaseEnv, Env.lookup]

private theorem fcEnv_lookup7 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 7 =
      some ⟨7, maskVal mask, .var⟩ := by
  rw [fcEnv_lookup_base pbytes n i0 base0 mask0 pos0 base mask pos extra h 7 (by decide)]
  simp [fcBaseEnv, Env.lookup]

private theorem fcEnv_lookup8 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 8 =
      some ⟨8, posVal pos, .var⟩ := by
  rw [fcEnv_lookup_base pbytes n i0 base0 mask0 pos0 base mask pos extra h 8 (by decide)]
  simp [fcBaseEnv, Env.lookup]

private theorem fcEnv_assign6 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos base' : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.assign?
        (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 6
        (baseVal base') =
      .ok (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base' mask pos) := by
  have hnone : Env.lookup extra 6 = none := fcExtra_none extra h 6 (by decide)
  rw [env_assign_append_none extra _ 6 (baseVal base') hnone]
  have hb : Env.assign?
      (fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 6 (baseVal base') =
      .ok (fcBaseEnv pbytes n i0 base0 mask0 pos0 base' mask pos) := by
    simp [fcBaseEnv, Env.assign?]
  rw [hb]

private theorem fcEnv_assign7 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos mask' : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.assign?
        (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 7
        (maskVal mask') =
      .ok (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask' pos) := by
  have hnone : Env.lookup extra 7 = none := fcExtra_none extra h 7 (by decide)
  rw [env_assign_append_none extra _ 7 (maskVal mask') hnone]
  have hb : Env.assign?
      (fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 7 (maskVal mask') =
      .ok (fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask' pos) := by
    simp [fcBaseEnv, Env.assign?]
  rw [hb]

private theorem fcEnv_assign8 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos pos' : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.assign?
        (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 8
        (posVal pos') =
      .ok (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos') := by
  have hnone : Env.lookup extra 8 = none := fcExtra_none extra h 8 (by decide)
  rw [env_assign_append_none extra _ 8 (posVal pos') hnone]
  have hb : Env.assign?
      (fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos) 8 (posVal pos') =
      .ok (fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask pos') := by
    simp [fcBaseEnv, Env.assign?]
  rw [hb]

private theorem fcState_lookup0 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra).env 0 =
      some ⟨0, fcSelfVal, .const⟩ :=
  fcEnv_lookup0 pbytes n i0 base0 mask0 pos0 base mask pos extra h

private theorem fcState_lookup4 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra).env 4 =
      some ⟨4, docVal, .const⟩ :=
  fcEnv_lookup4 pbytes n i0 base0 mask0 pos0 base mask pos extra h

private theorem fcState_lookup5 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra).env 5 =
      some ⟨5, nVal n, .const⟩ :=
  fcEnv_lookup5 pbytes n i0 base0 mask0 pos0 base mask pos extra h

private theorem fcState_lookup6 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra).env 6 =
      some ⟨6, baseVal base, .var⟩ :=
  fcEnv_lookup6 pbytes n i0 base0 mask0 pos0 base mask pos extra h

private theorem fcState_lookup7 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra).env 7 =
      some ⟨7, maskVal mask, .var⟩ :=
  fcEnv_lookup7 pbytes n i0 base0 mask0 pos0 base mask pos extra h

private theorem fcState_lookup8 (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (h : fcExtraOk extra) :
    Env.lookup (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra).env 8 =
      some ⟨8, posVal pos, .var⟩ :=
  fcEnv_lookup8 pbytes n i0 base0 mask0 pos0 base mask pos extra h

/-! ## Pure expression evaluation -/

private def fcExprDepth : Expr → Nat
  | .binop _ _ _ a b => 1 + max (fcExprDepth a) (fcExprDepth b)
  | .cast _ _ _ a => 1 + fcExprDepth a
  | .index _ _ a b => 1 + max (fcExprDepth a) (fcExprDepth b)
  | .deref _ _ a => 1 + fcExprDepth a
  | .field _ _ a _ => 1 + fcExprDepth a
  | .unop _ _ _ a => 1 + fcExprDepth a
  | .builtin _ _ _ args => 2 + args.foldr (fun a acc => max (fcExprDepth a) acc) 0
  | _ => 1

private def evalFCExpr (p : Program) (st : State) : Expr → Option Val
  | .unitLit _ => some (.scalar .unit)
  | .boolLit _ b => some (.scalar (.bool b))
  | .intLit _ t n => Val.ofIntAt? t n
  | .local _ x _ =>
      match Env.lookup st.env x with
      | some b => some b.val
      | none => none
  | .binop _ _ op a b =>
      match evalFCExpr p st a with
      | none => none
      | some va =>
          match evalFCExpr p st b with
          | none => none
          | some vb =>
              match evalBin op va vb with
              | .ok v => some v
              | .error _ => none
  | .unop _ _ op a =>
      match evalFCExpr p st a with
      | none => none
      | some va =>
          match evalUn op va with
          | .ok v => some v
          | .error _ => none
  | .cast _ k t a =>
      match evalFCExpr p st a with
      | none => none
      | some va =>
          match evalCast k t va with
          | .ok v => some v
          | .error _ => none
  | .index _ _ base idx =>
      match evalFCExpr p st base with
      | none => none
      | some vb =>
          match evalFCExpr p st idx with
          | none => none
          | some vi =>
              match evalIndex st.heap vb vi with
              | .ok v => some v
              | .error _ => none
  | .field _ _ a name =>
      match evalFCExpr p st a with
      | none => none
      | some va =>
          match va with
          | .singlePtr d elem =>
              match readPtrField? p d elem name st.heap with
              | .ok v => some v
              | .error _ => none
          | _ => none
  | .deref _ _ a =>
      match evalFCExpr p st a with
      | none => none
      | some va =>
          match va with
          | .singlePtr d elem =>
              match PtrOps.readElem? d elem st.heap with
              | .ok v => some v
              | .error _ => none
          | .manyPtr d elem =>
              match PtrOps.readElem? d elem st.heap with
              | .ok v => some v
              | .error _ => none
          | _ => none
  | .builtin _ ty b args =>
      match b, args with
      | .splat, [a] =>
          match evalFCExpr p st a with
          | none => none
          | some va =>
              match ty with
              | .vector n elem =>
                  if va.hasTy elem then
                    some (.vector elem (List.replicate n va))
                  else none
              | _ => none
      | .ctz, [a] =>
          match ty with
          | .int false 32 =>
              match evalFCExpr p st a with
              | none => none
              | some va =>
                  match va with
                  | .scalar (.int false 32 n) =>
                      if n = 0 then none
                      else if n < 2 ^ 32 then
                        Val.ofIntAt? (.int false 32) (ctzNatAux n 32)
                      else none
                  | _ => none
          | _ => none
      | _, _ => none
  | _ => none

private theorem fc_expr_eval (p : Program) (o : ExternOracle) :
    ∀ (fuel : Nat) (e : Expr) (st : State) (v : Val),
      fcExprDepth e ≤ fuel →
      evalFCExpr p st e = some v →
      runTask p o fuel (.expr st e) = .ev (.ok v st) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind F ih =>
      intro e st v hd he
      cases F with
      | zero =>
          have hpos : 0 < fcExprDepth e := by
            cases e <;> simp only [fcExprDepth] <;> omega
          omega
      | succ K =>
          cases e with
          | unitLit s =>
              simp only [evalFCExpr, Option.some.injEq] at he
              subst he
              rw [runTask.eq_def]
          | boolLit s b =>
              simp only [evalFCExpr, Option.some.injEq] at he
              subst he
              rw [runTask.eq_def]
          | intLit s t n =>
              simp only [evalFCExpr] at he
              cases hv : Val.ofIntAt? t n with
              | none => simp [hv] at he
              | some x =>
                  simp only [hv, Option.some.injEq] at he
                  subst he
                  rw [runTask.eq_def]
                  simp [hv]
          | «local» s x t =>
              simp only [evalFCExpr] at he
              cases hl : Env.lookup st.env x with
              | none => simp [hl] at he
              | some b =>
                  simp only [hl, Option.some.injEq] at he
                  subst he
                  rw [runTask.eq_def]
                  simp [hl]
          | binop s ty op a b =>
              simp only [fcExprDepth] at hd
              have hmax : max (fcExprDepth a) (fcExprDepth b) ≤ K := by omega
              have hda : fcExprDepth a ≤ K :=
                Nat.le_trans (Nat.le_max_left _ _) hmax
              have hdb : fcExprDepth b ≤ K :=
                Nat.le_trans (Nat.le_max_right _ _) hmax
              simp only [evalFCExpr] at he
              cases ha : evalFCExpr p st a with
              | none => simp [ha] at he
              | some va =>
                  simp only [ha] at he
                  cases hb : evalFCExpr p st b with
                  | none => simp [hb] at he
                  | some vb =>
                      simp only [hb] at he
                      cases ho : evalBin op va vb with
                      | error f => simp [ho] at he
                      | ok v0 =>
                          simp only [ho, Option.some.injEq] at he
                          subst he
                          have hRa := ih K (Nat.lt_succ_self K) a st va hda ha
                          have hRb := ih K (Nat.lt_succ_self K) b st vb hdb hb
                          exact runTask_expr_binop p o K st s ty op a b va vb v0
                            hRa hRb ho
          | unop s ty op a =>
              simp only [fcExprDepth] at hd
              have hda : fcExprDepth a ≤ K := by omega
              simp only [evalFCExpr] at he
              cases ha : evalFCExpr p st a with
              | none => simp [ha] at he
              | some va =>
                  simp only [ha] at he
                  cases hu : evalUn op va with
                  | error f => simp [hu] at he
                  | ok v0 =>
                      simp only [hu, Option.some.injEq] at he
                      subst he
                      have hRa := ih K (Nat.lt_succ_self K) a st va hda ha
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRa, hu]
          | cast s k t a =>
              simp only [fcExprDepth] at hd
              have hda : fcExprDepth a ≤ K := by omega
              simp only [evalFCExpr] at he
              cases ha : evalFCExpr p st a with
              | none => simp [ha] at he
              | some va =>
                  simp only [ha] at he
                  cases hc : evalCast k t va with
                  | error f => simp [hc] at he
                  | ok v0 =>
                      simp only [hc, Option.some.injEq] at he
                      subst he
                      have hRa := ih K (Nat.lt_succ_self K) a st va hda ha
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRa, hc]
          | index s ty base idx =>
              simp only [fcExprDepth] at hd
              have hmax : max (fcExprDepth base) (fcExprDepth idx) ≤ K := by omega
              have hdb : fcExprDepth base ≤ K :=
                Nat.le_trans (Nat.le_max_left _ _) hmax
              have hdi : fcExprDepth idx ≤ K :=
                Nat.le_trans (Nat.le_max_right _ _) hmax
              simp only [evalFCExpr] at he
              cases hb : evalFCExpr p st base with
              | none => simp [hb] at he
              | some vb =>
                  simp only [hb] at he
                  cases hi : evalFCExpr p st idx with
                  | none => simp [hi] at he
                  | some vi =>
                      simp only [hi] at he
                      cases hev : evalIndex st.heap vb vi with
                      | error f => simp [hev] at he
                      | ok v0 =>
                          simp only [hev, Option.some.injEq] at he
                          subst he
                          have hRb := ih K (Nat.lt_succ_self K) base st vb hdb hb
                          have hRi := ih K (Nat.lt_succ_self K) idx st vi hdi hi
                          rw [runTask.eq_def]
                          simp [evalThen, TaskRes.asEval, hRb, hRi, hev]
          | field s ty a name =>
              simp only [fcExprDepth] at hd
              have hda : fcExprDepth a ≤ K := by omega
              simp only [evalFCExpr] at he
              cases ha : evalFCExpr p st a with
              | none => simp [ha] at he
              | some va =>
                  simp only [ha] at he
                  cases va with
                  | singlePtr d elem =>
                      cases hr : readPtrField? p d elem name st.heap with
                      | error f => simp [hr] at he
                      | ok v0 =>
                          simp only [hr, Option.some.injEq] at he
                          subst he
                          rw [show K + 1 = K + 1 by rfl]
                          have hRa := ih K (Nat.lt_succ_self K) a st
                            (.singlePtr d elem) hda ha
                          rw [runTask.eq_def]
                          simp [evalThen, TaskRes.asEval, hRa, hr]
                  | _ => simp [evalFCExpr, ha] at he
          | deref s ty a =>
              simp only [fcExprDepth] at hd
              have hda : fcExprDepth a ≤ K := by omega
              simp only [evalFCExpr] at he
              cases ha : evalFCExpr p st a with
              | none => simp [ha] at he
              | some va =>
                  simp only [ha] at he
                  cases va with
                  | singlePtr d elem =>
                      cases hr : PtrOps.readElem? d elem st.heap with
                      | error f => simp [hr] at he
                      | ok v0 =>
                          simp only [hr, Option.some.injEq] at he
                          subst he
                          have hRa := ih K (Nat.lt_succ_self K) a st
                            (.singlePtr d elem) hda ha
                          rw [runTask.eq_def]
                          simp [evalThen, TaskRes.asEval, hRa, hr,
                            liftAccessExcept]
                  | manyPtr d elem =>
                      cases hr : PtrOps.readElem? d elem st.heap with
                      | error f => simp [hr] at he
                      | ok v0 =>
                          simp only [hr, Option.some.injEq] at he
                          subst he
                          have hRa := ih K (Nat.lt_succ_self K) a st
                            (.manyPtr d elem) hda ha
                          rw [runTask.eq_def]
                          simp [evalThen, TaskRes.asEval, hRa, hr,
                            liftAccessExcept]
                  | _ => simp [evalFCExpr, ha] at he
          | builtin s ty b args =>
              cases b with
              | splat =>
                  simp only [fcExprDepth] at hd
                  cases args with
                  | nil => simp [evalFCExpr] at he
                  | cons a rest =>
                      cases rest with
                      | cons _ _ => simp [evalFCExpr] at he
                      | nil =>
                          obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
                          subst hK'
                          simp only [evalFCExpr] at he
                          cases ha : evalFCExpr p st a with
                          | none => simp [ha] at he
                          | some va =>
                              simp only [ha] at he
                              cases ty with
                              | vector n elem =>
                                  by_cases hty : va.hasTy elem = true
                                  · simp only [hty, if_true, Option.some.injEq] at he
                                    subst he
                                    have hda' : fcExprDepth a ≤ K' := by
                                      simp [fcExprDepth] at hd
                                      omega
                                    have hrun := ih K' (by omega) a st va hda' ha
                                    have hs := runTask_expr_splat p o K' st s
                                      n elem a va st hrun hty
                                    simpa [Nat.add_assoc] using hs
                                  · simp [hty] at he
                              | _ => simp at he
              | ctz =>
                  simp only [fcExprDepth] at hd
                  cases args with
                  | nil => simp [evalFCExpr] at he
                  | cons a rest =>
                      cases rest with
                      | cons _ _ => simp [evalFCExpr] at he
                      | nil =>
                          have hda : fcExprDepth a ≤ K := by
                            simp [fcExprDepth] at hd
                            omega
                          cases ty with
                          | int s w =>
                              cases s with
                              | true => simp [evalFCExpr] at he
                              | false =>
                                  by_cases hw : w = 32
                                  · subst hw
                                    simp only [evalFCExpr] at he
                                    cases ha : evalFCExpr p st a with
                                    | none => simp [ha] at he
                                    | some va =>
                                        simp only [ha] at he
                                        cases va with
                                        | scalar sv =>
                                            cases sv with
                                            | int s2 w2 n =>
                                                cases s2 with
                                                | true => simp at he
                                                | false =>
                                                    by_cases hw2 : w2 = 32
                                                    · subst hw2
                                                      simp only [evalFCExpr] at he
                                                      by_cases hn0 : n = 0
                                                      · simp [hn0] at he
                                                      · have hn0' : (n = 0) = False := by simp [hn0]
                                                        simp only [hn0', if_false] at he
                                                        by_cases hnw : n < 2 ^ 32
                                                        · have hnw' : (n < 2 ^ 32) = True := by simp [hnw]
                                                          simp only [hnw', if_true] at he
                                                          have hRa := ih K (Nat.lt_succ_self K) a st
                                                            (.scalar (.int false 32 n)) hda ha
                                                          rw [runTask.eq_def]
                                                          simp [evalThen, TaskRes.asEval, hRa,
                                                            Val.ty?, Val.asNat?, hn0', hnw', he]
                                                        · simp [hnw] at he
                                                    · simp [hw2] at he
                                            | unit => simp at he
                                            | bool _ => simp at he
                                            | f64 _ => simp at he
                                        | _ => simp [evalFCExpr, ha] at he
                                  · simp [evalFCExpr, hw] at he
                          | _ => simp [evalFCExpr] at he
              | _ => simp [evalFCExpr] at he
          | f64Lit _ _ => simp [evalFCExpr] at he
          | strLit _ _ => simp [evalFCExpr] at he
          | errLit _ _ _ => simp [evalFCExpr] at he
          | nullLit _ _ => simp [evalFCExpr] at he
          | undefinedLit _ _ => simp [evalFCExpr] at he
          | len _ _ => simp [evalFCExpr] at he
          | subslice _ _ _ _ _ => simp [evalFCExpr] at he
          | unwrapOpt _ _ _ => simp [evalFCExpr] at he
          | orelseE _ _ _ _ => simp [evalFCExpr] at he
          | catchE _ _ _ _ _ _ => simp [evalFCExpr] at he
          | tryE _ _ _ _ => simp [evalFCExpr] at he
          | switchE _ _ _ _ _ => simp [evalFCExpr] at he
          | ifE _ _ _ _ _ => simp [evalFCExpr] at he
          | call _ _ _ _ => simp [evalFCExpr] at he
          | callExtern _ _ _ _ => simp [evalFCExpr] at he
          | callIndirect _ _ _ _ => simp [evalFCExpr] at he
          | typeRef _ _ => simp [evalFCExpr] at he
          | structLit _ _ _ => simp [evalFCExpr] at he
          | arrayLit _ _ _ => simp [evalFCExpr] at he
          | addrOf _ _ _ => simp [evalFCExpr] at he
          | comptimeConst _ _ _ => simp [evalFCExpr] at he
          | tableConst _ _ _ => simp [evalFCExpr] at he

/-! ## Named source pieces -/

private abbrev s : Span := fcSpan

private def docFieldExpr : Expr :=
  .field s docTy (.local s 0 fcParserTy) "doc"

private def nFieldExpr : Expr :=
  .field s Ty.u64 (.local s 0 fcParserTy) "n"

private def docLocE : Expr := .local s 4 docTy
private def baseLocE : Expr := .local s 6 Ty.u64
private def maskLocE : Expr := .local s 7 Ty.u32
private def posLocE : Expr := .local s 8 Ty.u64
private def advLocE : Expr := .local s 10 Ty.bool
private def nextLocE : Expr := .local s 11 Ty.u64
private def clearLocE : Expr := .local s 12 (Ty.int false 5)

private def cExpr : Expr :=
  .index s Ty.u8 docLocE (.cast s .intCast Ty.u64 posLocE)

private def condQuote : Expr :=
  .binop s Ty.bool .eq (.local s 9 Ty.u8) (.intLit s Ty.u8 34)

private def condBack : Expr :=
  .binop s Ty.bool .eq (.local s 9 Ty.u8) (.intLit s Ty.u8 92)

private def nextExpr : Expr :=
  .binop s Ty.u64 .add posLocE (.intLit s Ty.u64 2)

private def baseAdd32Expr : Expr :=
  .binop s Ty.u64 .add baseLocE (.intLit s Ty.u64 32)

private def condNextGe : Expr :=
  .binop s Ty.bool .ge nextLocE baseAdd32Expr

private def clearExpr : Expr :=
  .cast s .intCast (Ty.int false 5)
    (.binop s Ty.u64 .sub nextLocE baseLocE)

private def maskClearExpr : Expr :=
  .binop s Ty.u32 .bitAnd maskLocE
    (.unop s Ty.u32 .bitNot
      (.binop s Ty.u32 .sub
        (.binop s Ty.u32 .shl
          (.cast s .ascribe Ty.u32 (.intLit s Ty.u32 1))
          (.cast s .ascribe Ty.u32 clearLocE))
        (.intLit s Ty.u32 1)))

private def maskMinusExpr : Expr :=
  .binop s Ty.u32 .bitAnd maskLocE
    (.binop s Ty.u32 .sub maskLocE (.intLit s Ty.u32 1))

private def condCont : Expr :=
  .binop s Ty.bool .and
    (.unop s Ty.bool .not advLocE)
    (.binop s Ty.bool .ne maskLocE (.intLit s Ty.u32 0))

private def posCtzExpr : Expr :=
  .binop s Ty.u64 .add baseLocE
    (.cast s .ascribe Ty.u64
      (.builtin s Ty.u32 .ctz [maskLocE]))

private def condAdvance : Expr := advLocE

private def guardBase : Expr :=
  .binop s Ty.bool .gt baseAdd32Expr (.local s 5 Ty.u64)

private def tailCallExpr : Expr :=
  .call s 1 (Ty.errorUnion [0, 1, 2, 3] (Ty.int false 64))
    [.local s 0 fcParserTy, baseLocE]

private def ptrAddrExpr : Expr :=
  .binop s docTy .add docLocE
    (.cast s .ascribe Ty.u64
      (.cast s .intCast Ty.u64 baseLocE))

private def condMaskZero : Expr :=
  .binop s Ty.bool .eq maskLocE (.intLit s Ty.u32 0)

private def maskCallArg (loc : LocalId) : Expr :=
  .deref s (.vector 32 Ty.u8)
    (.cast s .ascribe (.ptr true (.vector 32 Ty.u8))
      (.cast s .ptrCast (.ptr true (.vector 32 Ty.u8))
        (.local s loc (Ty.manyPtr true Ty.u8))))

private def maskCallExpr (loc : LocalId) : Expr :=
  .call s 2 Ty.u32 [maskCallArg loc]

private def fcSkip : Stmt := .skip s
private def retPosStmt : Stmt := .ret s posLocE
private def retTailStmt : Stmt := .ret s tailCallExpr
private def assignBaseNext : Stmt := .assign s 6 nextLocE
private def assignAdvTrue : Stmt := .assign s 10 (.boolLit s true)
private def assignMaskClear : Stmt := .assign s 7 maskClearExpr
private def assignMaskMinus : Stmt := .assign s 7 maskMinusExpr
private def assignBaseAdd32 : Stmt := .assign s 6 baseAdd32Expr
private def assignPosCtz : Stmt := .assign s 8 posCtzExpr
private def assignMaskCall (loc : LocalId) : Stmt :=
  .assign s 7 (maskCallExpr loc)

private def fcIteGeNext : Stmt :=
  .ite s condNextGe
    (.seq s assignBaseNext (.seq s assignAdvTrue fcSkip))
    (.decl s .const 12 (Ty.int false 5) clearExpr
      (.seq s assignMaskClear fcSkip))

private def fcDeclNext : Stmt :=
  .decl s .const 11 Ty.u64 nextExpr
    (.seq s fcIteGeNext fcSkip)

private def fcIteBackslash : Stmt :=
  .ite s condBack fcDeclNext
    (.seq s assignMaskMinus fcSkip)

private def fcIteCondCont : Stmt :=
  .ite s condCont
    (.seq s assignPosCtz (.cont s))
    fcSkip

private def fcIteAdvance : Stmt :=
  .ite s condAdvance
    (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)
    (.seq s assignBaseAdd32
      (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))

private def fcInnerWhileBody : Stmt :=
  .seq s assignBaseAdd32
    (.seq s (.ite s guardBase retTailStmt fcSkip)
      (.decl s .const 12 docTy ptrAddrExpr
        (.seq s (assignMaskCall 12) fcSkip)))

private def fcInnerWhile : Stmt :=
  .while s condMaskZero none fcInnerWhileBody

private def fcDeclP : Stmt :=
  .decl s .const 11 docTy ptrAddrExpr
    (.seq s (assignMaskCall 11)
      (.seq s fcInnerWhile
        (.seq s assignPosCtz fcSkip)))

private def fcAfterBackslash : Stmt :=
  .seq s fcIteCondCont (.seq s fcIteAdvance fcDeclP)

private def fcDeclAdvance : Stmt :=
  .decl s .var 10 Ty.bool (.boolLit s false)
    (.seq s fcIteBackslash fcAfterBackslash)

private def fcWhileBody : Stmt :=
  .decl s .const 9 Ty.u8 cExpr
    (.seq s (.ite s condQuote retPosStmt fcSkip) fcDeclAdvance)

private def fcOuterWhile : Stmt :=
  .while s (.boolLit s true) none fcWhileBody

private def fcTopBody : Stmt :=
  .decl s .const 4 docTy docFieldExpr
    (.decl s .const 5 Ty.u64 nFieldExpr
      (.decl s .var 6 Ty.u64 (.local s 1 Ty.u64)
        (.decl s .var 7 Ty.u32 (.local s 2 Ty.u32)
          (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
            (.seq s fcOuterWhile fcSkip)))))

attribute [simp] fcSkip retPosStmt retTailStmt assignBaseNext assignAdvTrue
  assignMaskClear assignMaskMinus assignBaseAdd32 assignPosCtz assignMaskCall
  fcIteGeNext fcDeclNext fcIteBackslash fcIteCondCont fcIteAdvance fcInnerWhileBody
  fcInnerWhile fcDeclP fcAfterBackslash fcDeclAdvance fcWhileBody fcOuterWhile

private theorem findCloseFunc_body_eq : findCloseFunc.body = fcTopBody := rfl

/-! ## Pointer and vector read facts -/

private def fcPtrAt (base : Nat) : PtrDesc :=
  { alloc := 1, offset := base, elem := .u8, isConst := true, many := true }

private def fcVecPtr (base : Nat) : PtrDesc :=
  { alloc := 1, offset := base, elem := .u8, isConst := true, many := false }

private def fcLanes (pbytes : Nat → UInt8) (base : Nat) : List Val :=
  (List.range 32).map fun j =>
    .scalar (.int false 8 (pbytes (base + j)).toNat)

private theorem fcHeap_lookup (pbytes : Nat → UInt8) (n i0 : Nat) :
    (parserDocHeap pbytes n i0).lookup 1 = some (docAlloc pbytes n) :=
  parserDocHeap_lookup1 pbytes n i0

private theorem fcReadByte (pbytes : Nat → UInt8) (n i0 off k : Nat)
    (hk : off + k < n) :
    Ptr.read? (fcVecPtr off) (parserDocHeap pbytes n i0) k =
      .ok (pbytes (off + k)).toNat := by
  have hlook := fcHeap_lookup pbytes n i0
  have hun : Ptr.uninit? (docAlloc pbytes n) (off + k) 1 = none := by
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, docAlloc, hk]
  have hfault : Ptr.readFault? (fcVecPtr off) (parserDocHeap pbytes n i0) k =
      none := by
    unfold Ptr.readFault?
    simp only [fcVecPtr, hlook, Zjson.Core.Ty.bytes_u8, Nat.mul_one]
    have hb : decide (off + k + 1 ≤ (docAlloc pbytes n).extent) = true := by
      have hle : off + k + 1 ≤ n := by omega
      simp [docAlloc, hle]
    rw [if_pos hb]
    exact hun
  have hbytes : Ptr.bytesNat (docAlloc pbytes n) (off + k) 1 =
      (pbytes (off + k)).toNat := by
    simp [Ptr.bytesNat, docAlloc, hk]
  unfold Ptr.read?
  rw [hfault]
  simp [hlook, fcVecPtr, hbytes]

private theorem fcReadVecU8Aux_spec (pbytes : Nat → UInt8) (n i0 off lanes : Nat)
    (hbound : off + lanes ≤ n) :
    ∀ k, k ≤ lanes →
      PtrOps.readVecU8Aux (fcVecPtr off) (parserDocHeap pbytes n i0) lanes k =
        .ok ((List.range (lanes - k)).map fun j =>
          .scalar (.int false 8 (pbytes (off + k + j)).toNat)) := by
  have key : ∀ d k, d = lanes - k → k ≤ lanes →
      PtrOps.readVecU8Aux (fcVecPtr off) (parserDocHeap pbytes n i0) lanes k =
        .ok ((List.range (lanes - k)).map fun j =>
          .scalar (.int false 8 (pbytes (off + k + j)).toNat)) := by
    intro d
    induction d with
    | zero =>
        intro k hd hk
        have hnot : ¬ k < lanes := by omega
        have hzero : lanes - k = 0 := by omega
        rw [PtrOps.readVecU8Aux.eq_def]
        simp [hnot, hzero]
    | succ d ih =>
        intro k hd hk
        have hklt : k < lanes := by omega
        have hk' : k + 1 ≤ lanes := by omega
        have hd' : d = lanes - (k + 1) := by omega
        rw [PtrOps.readVecU8Aux.eq_def]
        simp only [if_pos hklt]
        rw [fcReadByte pbytes n i0 off k (by omega)]
        · simp only [Except.ok.injEq]
          rw [ih (k + 1) hd' hk']
          simp only [Except.ok.injEq]
          rw [show lanes - k = (lanes - (k + 1)) + 1 by omega,
            List.range_succ_eq_map]
          simp only [List.map_cons]
          have hhead :
              Val.scalar (.int false 8 (pbytes (off + k)).toNat) =
                Val.scalar (.int false 8 (pbytes (off + k + 0)).toNat) := by
            simp
          rw [hhead]
          congr 1
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro j hj
          have hidx : off + k + (Nat.succ j) = off + (k + 1) + j := by omega
          rw [hidx]
  intro k hk
  exact key (lanes - k) k rfl hk

private theorem fcReadVec (pbytes : Nat → UInt8) (n i0 base : Nat)
    (hbound : base + 32 ≤ n) :
    PtrOps.readVec? (fcVecPtr base) 32 Ty.u8 (parserDocHeap pbytes n i0) =
      .ok (.vector Ty.u8 (fcLanes pbytes base)) := by
  simp only [PtrOps.readVec?]
  have hbp : ({ fcVecPtr base with elem := Zjson.Core.Ty.u8 } : PtrDesc) =
      fcVecPtr base := rfl
  rw [hbp, fcReadVecU8Aux_spec pbytes n i0 base 32 hbound 0 (by omega)]
  simp [fcLanes]

private theorem evalCast_intCast_u64 (a : Nat) (ha : a < 2 ^ 64) :
    evalCast .intCast Ty.u64 (.scalar (.int false 64 a)) =
      .ok (.scalar (.int false 64 a)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.u64, ha]

private theorem evalCast_ascribe_u64 (a : Nat) (ha : a < 2 ^ 64) :
    evalCast .ascribe Ty.u64 (.scalar (.int false 64 a)) =
      .ok (.scalar (.int false 64 a)) := by
  simp [evalCast, Ty.u64, ha]

private theorem evalCast_ascribe_u32 (a : Nat) (ha : a < 2 ^ 32) :
    evalCast .ascribe Ty.u32 (.scalar (.int false 32 a)) =
      .ok (.scalar (.int false 32 a)) := by
  simp [evalCast, Ty.u32, ha]

private theorem evalCast_ascribe_u5_u32 (a : Nat) (ha : a < 2 ^ 5) :
    evalCast .ascribe Ty.u32 (.scalar (.int false 5 a)) =
      .ok (.scalar (.int false 32 a)) := by
  have ha32 : a < 2 ^ 32 := by omega
  simp [evalCast, Ty.u32, ha32]

private theorem evalBin_eq_u (w a b : Nat) :
    evalBin .eq (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a = b)))) := by
  simp [evalBin, sc_val_int_eq_decide]

private theorem fc_val_int_ne_decide (w x y : Nat) :
    (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      decide (x ≠ y) := by
  have h : (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      !(Val.scalar (.int false w x) == Val.scalar (.int false w y)) := rfl
  rw [h, sc_val_int_eq_decide]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hd : decide (x = y) = false := decide_eq_false hxy
    have hdn : decide (x ≠ y) = true := decide_eq_true hxy
    rw [hd, hdn]; rfl

private theorem evalBin_ne_u (w a b : Nat) :
    evalBin .ne (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (a ≠ b)))) := by
  simp [evalBin, fc_val_int_ne_decide]

private theorem evalBin_ge_u (w a b : Nat) :
    evalBin .ge (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (b ≤ a)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_gt_u (w a b : Nat) :
    evalBin .gt (.scalar (.int false w a)) (.scalar (.int false w b)) =
      .ok (.scalar (.bool (decide (b < a)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_sub_u64 (m n : Nat) (hm : m < 2 ^ 64) (hn : n ≤ m) :
    evalBin .sub (.scalar (.int false 64 m)) (.scalar (.int false 64 n)) =
      .ok (.scalar (.int false 64 (m - n))) := by
  have hsub : m - n < 2 ^ 64 := by omega
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hn, hsub]

private theorem evalBin_sub_u32 (m n : Nat) (hm : m < 2 ^ 32) (hn : n ≤ m) :
    evalBin .sub (.scalar (.int false 32 m)) (.scalar (.int false 32 n)) =
      .ok (.scalar (.int false 32 (m - n))) := by
  have hsub : m - n < 2 ^ 32 := by omega
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hn, hsub]

private theorem evalBin_bitAnd_u32 (m n : Nat) (hm : m < 2 ^ 32)
    (hn : n < 2 ^ 32) :
    evalBin .bitAnd (.scalar (.int false 32 m)) (.scalar (.int false 32 n)) =
      .ok (.scalar (.int false 32 (m &&& n))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_shl_u32 (m l : Nat) (hm : m < 2 ^ 32) (hl : l < 32) :
    evalBin .shl (.scalar (.int false 32 m)) (.scalar (.int false 32 l)) =
      .ok (.scalar (.int false 32 ((m * 2 ^ l) % 2 ^ 32))) := by
  simp [evalBin, Val.ty?, Val.asNat?, hl]

private theorem evalUn_bitNot_u32 (m : Nat) (hm : m < 2 ^ 32) :
    evalUn .bitNot (.scalar (.int false 32 m)) =
      .ok (.scalar (.int false 32 ((2 ^ 32 - 1) - m))) := by
  simp [evalUn, Val.ty?, Val.asNat?]

private theorem evalCast_ptrCast_vec32_base (base : Nat) :
    evalCast .ptrCast (.ptr true (.vector 32 Ty.u8))
        (.manyPtr (fcPtrAt base) Ty.u8) =
      .ok (.singlePtr (fcVecPtr base) (.vector 32 Ty.u8)) := by
  simp [evalCast, Ty.toCoreTy?, fcPtrAt, fcVecPtr]

private theorem evalCast_ascribe_vec32Ptr_base (base : Nat) :
    evalCast .ascribe (.ptr true (.vector 32 Ty.u8))
        (.singlePtr (fcVecPtr base) (.vector 32 Ty.u8)) =
      .ok (.singlePtr (fcVecPtr base) (.vector 32 Ty.u8)) := by
  have hty : (Ty.vector 32 Ty.u8 == Ty.vector 32 Ty.u8) = true :=
    ty_beq_self (.vector 32 Ty.u8)
  simp [evalCast, fcVecPtr, hty]

private theorem add_fcPtr (base : Nat) (hb : base < 2 ^ 64) :
    PtrOps.add? docPtrDesc base = some (fcPtrAt base) := by
  have hle : base ≤ Zjson.Core.SliceDesc.maxUsize := by
    have hm : Zjson.Core.SliceDesc.maxUsize = 2 ^ 64 - 1 := rfl
    rw [hm]
    omega
  simp [PtrOps.add?, docPtrDesc, fcPtrAt, Zjson.Core.Ty.bytes_u8, hle]

private theorem evalCast_ascribe_u32_u64 (a : Nat) (ha : a < 2 ^ 32) :
    evalCast .ascribe Ty.u64 (.scalar (.int false 32 a)) =
      .ok (.scalar (.int false 64 a)) := by
  have ha64 : a < 2 ^ 64 := by omega
  simp [evalCast, Ty.u64, ha64]

private theorem evalCast_intCast_u5 (a : Nat) (ha : a < 2 ^ 5) :
    evalCast .intCast (Ty.int false 5) (.scalar (.int false 64 a)) =
      .ok (.scalar (.int false 5 a)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, ha]

private theorem evalBin_add_ptr_many_fc (d : PtrDesc) (e : Ty) (n : Nat)
    (he : e.elemAddOK = true) (hs : e.byteSize? = some d.elem.bytes) :
    evalBin .add (.manyPtr d e) (.scalar (.int false 64 n)) =
      match PtrOps.add? d n with
      | some d' => .ok (.manyPtr d' e)
      | none => .error .overflow := by
  unfold evalBin
  simp [he, hs]
  cases h : PtrOps.add? d n <;> rfl

private theorem evalBin_add_ptr_doc (base : Nat) (hb : base < 2 ^ 64) :
    evalBin .add (.manyPtr docPtrDesc Ty.u8) (.scalar (.int false 64 base)) =
      .ok (.manyPtr (fcPtrAt base) Ty.u8) := by
  have h := evalBin_add_ptr_many_fc docPtrDesc Ty.u8 base
    (by decide) (by decide)
  simpa [add_fcPtr base hb] using h

private theorem evalFC_local (p : Program) (st : State) (x : LocalId) (ty : Ty)
    (b : Binding) (h : Env.lookup st.env x = some b) :
    evalFCExpr p st (.local s x ty) = some b.val := by
  simp [evalFCExpr, s, h]

private theorem evalFC_intLit (p : Program) (st : State) (ty : Ty) (n : Nat)
    (v : Val) (h : Val.ofIntAt? ty n = some v) :
    evalFCExpr p st (.intLit s ty n) = some v := by
  simp [evalFCExpr, s, h]

private theorem evalFC_boolLit (p : Program) (st : State) (b : Bool) :
    evalFCExpr p st (.boolLit s b) = some (.scalar (.bool b)) := by
  simp [evalFCExpr, s]

private theorem evalFC_binop (p : Program) (st : State) (ty : Ty)
    (op : BinOp) (a b : Expr) (va vb v : Val)
    (ha : evalFCExpr p st a = some va)
    (hb : evalFCExpr p st b = some vb)
    (hr : evalBin op va vb = .ok v) :
    evalFCExpr p st (.binop s ty op a b) = some v := by
  simp [evalFCExpr, s, ha, hb, hr]

private theorem evalFC_unop (p : Program) (st : State) (ty : Ty)
    (op : UnOp) (a : Expr) (va v : Val)
    (ha : evalFCExpr p st a = some va)
    (hu : evalUn op va = .ok v) :
    evalFCExpr p st (.unop s ty op a) = some v := by
  simp [evalFCExpr, s, ha, hu]

private theorem evalFC_cast (p : Program) (st : State) (k : CastKind)
    (ty : Ty) (a : Expr) (va v : Val)
    (ha : evalFCExpr p st a = some va)
    (hc : evalCast k ty va = .ok v) :
    evalFCExpr p st (.cast s k ty a) = some v := by
  simp [evalFCExpr, s, ha, hc]

private theorem evalFC_index (p : Program) (st : State) (ty : Ty)
    (base idx : Expr) (vb vi v : Val)
    (hb : evalFCExpr p st base = some vb)
    (hi : evalFCExpr p st idx = some vi)
    (hev : evalIndex st.heap vb vi = .ok v) :
    evalFCExpr p st (.index s ty base idx) = some v := by
  simp [evalFCExpr, s, hb, hi, hev]

private theorem evalFC_deref_single (p : Program) (st : State) (ty : Ty)
    (a : Expr) (d : PtrDesc) (elem : Ty) (v : Val)
    (ha : evalFCExpr p st a = some (.singlePtr d elem))
    (hr : PtrOps.readElem? d elem st.heap = .ok v) :
    evalFCExpr p st (.deref s ty a) = some v := by
  simp [evalFCExpr, s, ha, hr]

private theorem evalFC_ctz32 (p : Program) (st : State) (a : Expr) (n : Nat) (v : Val)
    (ha : evalFCExpr p st a = some (.scalar (.int false 32 n)))
    (hne : n ≠ 0) (hlt : n < 2 ^ 32)
    (hv : Val.ofIntAt? (.int false 32) (ctzNatAux n 32) = some v) :
    evalFCExpr p st (.builtin s Ty.u32 .ctz [a]) = some v := by
  have hn0 : (n = 0) = False := by simp [hne]
  have hnw : (n < 2 ^ 32) = True := by simp [hlt]
  simp [evalFCExpr, s, ha, hn0, hnw, hv]

private theorem evalFC_baseLoc (p : Program) {st : State} {base : Nat}
    (h6 : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩) :
    evalFCExpr p st baseLocE = some (.scalar (.int false 64 base)) := by
  simp [evalFCExpr, baseLocE, s, h6, baseVal]

private theorem evalFC_maskLoc (p : Program) {st : State} {mask : Nat}
    (h7 : Env.lookup st.env 7 = some ⟨7, maskVal mask, .var⟩) :
    evalFCExpr p st maskLocE = some (.scalar (.int false 32 mask)) := by
  simp [evalFCExpr, maskLocE, s, h7, maskVal]

private theorem evalFC_posLoc (p : Program) {st : State} {pos : Nat}
    (h8 : Env.lookup st.env 8 = some ⟨8, posVal pos, .var⟩) :
    evalFCExpr p st posLocE = some (.scalar (.int false 64 pos)) := by
  simp [evalFCExpr, posLocE, s, h8, posVal]

private theorem evalFC_advLoc (p : Program) {st : State} {a : Bool}
    (h10 : Env.lookup st.env 10 = some ⟨10, .scalar (.bool a), .var⟩) :
    evalFCExpr p st advLocE = some (.scalar (.bool a)) := by
  simp [evalFCExpr, advLocE, s, h10]

private theorem evalFC_nextLoc (p : Program) {st : State} {next : Nat}
    (h11 : Env.lookup st.env 11 = some ⟨11, .scalar (.int false 64 next), .const⟩) :
    evalFCExpr p st nextLocE = some (.scalar (.int false 64 next)) := by
  simp [evalFCExpr, nextLocE, s, h11]

private theorem evalFC_clearLoc (p : Program) {st : State} {clear : Nat}
    (h12 : Env.lookup st.env 12 =
      some ⟨12, .scalar (.int false 5 clear), .const⟩) :
    evalFCExpr p st clearLocE = some (.scalar (.int false 5 clear)) := by
  simp [evalFCExpr, clearLocE, s, h12]

private theorem evalFC_cExpr (p : Program) {st : State}
    {pbytes : Nat → UInt8} {n i0 pos : Nat}
    (h4 : Env.lookup st.env 4 = some ⟨4, docVal, .const⟩)
    (h8 : Env.lookup st.env 8 = some ⟨8, posVal pos, .var⟩)
    (hheap : st.heap = parserDocHeap pbytes n i0)
    (hpos64 : pos < 2 ^ 64) (hpos : pos < n) :
    evalFCExpr p st cExpr = some (.scalar (.int false 8 (pbytes pos).toNat)) := by
  have hdoc : evalFCExpr p st docLocE = some docVal :=
    evalFC_local p st 4 docTy ⟨4, docVal, .const⟩ h4
  have hposE : evalFCExpr p st posLocE = some (.scalar (.int false 64 pos)) :=
    evalFC_posLoc p h8
  have hcast : evalFCExpr p st (.cast s .intCast Ty.u64 posLocE) =
      some (.scalar (.int false 64 pos)) :=
    evalFC_cast p st .intCast Ty.u64 posLocE (.scalar (.int false 64 pos))
      (.scalar (.int false 64 pos)) hposE (evalCast_intCast_u64 pos hpos64)
  have hexv : evalIndex st.heap docVal (.scalar (.int false 64 pos)) =
      .ok (.scalar (.int false 8 (pbytes pos).toNat)) := by
    rw [hheap]
    exact evalIndex_docByte (parserDocHeap pbytes n i0) pbytes n pos hpos
      (fcHeap_lookup pbytes n i0)
  simpa only [cExpr] using
    evalFC_index p st Ty.u8 docLocE (.cast s .intCast Ty.u64 posLocE)
      docVal (.scalar (.int false 64 pos))
      (.scalar (.int false 8 (pbytes pos).toNat)) hdoc hcast hexv

private theorem evalFC_condQuote (p : Program) {st : State} {c : Nat}
    (h9 : Env.lookup st.env 9 =
      some ⟨9, .scalar (.int false 8 c), .const⟩) :
    evalFCExpr p st condQuote =
      some (.scalar (.bool (decide (c = 34)))) := by
  have hc : evalFCExpr p st (.local s 9 Ty.u8) = some (.scalar (.int false 8 c)) :=
    evalFC_local p st 9 Ty.u8 ⟨9, .scalar (.int false 8 c), .const⟩ h9
  have hlit : evalFCExpr p st (.intLit s Ty.u8 34) =
      some (.scalar (.int false 8 34)) :=
    evalFC_intLit p st Ty.u8 34 (.scalar (.int false 8 34)) (by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8])
  simpa only [condQuote] using
    evalFC_binop p st Ty.bool .eq (.local s 9 Ty.u8) (.intLit s Ty.u8 34)
      (.scalar (.int false 8 c)) (.scalar (.int false 8 34))
      (.scalar (.bool (decide (c = 34)))) hc hlit (evalBin_eq_u 8 c 34)

private theorem evalFC_condBack (p : Program) {st : State} {c : Nat}
    (h9 : Env.lookup st.env 9 =
      some ⟨9, .scalar (.int false 8 c), .const⟩) :
    evalFCExpr p st condBack =
      some (.scalar (.bool (decide (c = 92)))) := by
  have hc : evalFCExpr p st (.local s 9 Ty.u8) = some (.scalar (.int false 8 c)) :=
    evalFC_local p st 9 Ty.u8 ⟨9, .scalar (.int false 8 c), .const⟩ h9
  have hlit : evalFCExpr p st (.intLit s Ty.u8 92) =
      some (.scalar (.int false 8 92)) :=
    evalFC_intLit p st Ty.u8 92 (.scalar (.int false 8 92)) (by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8])
  simpa only [condBack] using
    evalFC_binop p st Ty.bool .eq (.local s 9 Ty.u8) (.intLit s Ty.u8 92)
      (.scalar (.int false 8 c)) (.scalar (.int false 8 92))
      (.scalar (.bool (decide (c = 92)))) hc hlit (evalBin_eq_u 8 c 92)

private theorem evalFC_nextExpr (p : Program) {st : State} {pos : Nat}
    (h8 : Env.lookup st.env 8 = some ⟨8, posVal pos, .var⟩)
    (hpos64 : pos < 2 ^ 64) (hsafe : pos + 2 < 2 ^ 64) :
    evalFCExpr p st nextExpr = some (.scalar (.int false 64 (pos + 2))) := by
  have hpos := evalFC_posLoc p h8
  have hlit : evalFCExpr p st (.intLit s Ty.u64 2) =
      some (.scalar (.int false 64 2)) :=
    evalFC_intLit p st Ty.u64 2 (.scalar (.int false 64 2)) (by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64])
  simpa only [nextExpr] using
    evalFC_binop p st Ty.u64 .add posLocE (.intLit s Ty.u64 2)
      (.scalar (.int false 64 pos)) (.scalar (.int false 64 2))
      (.scalar (.int false 64 (pos + 2))) hpos hlit
      (sc_evalBin_add_u64 pos 2 hsafe)

private theorem evalFC_baseAdd32 (p : Program) {st : State} {base : Nat}
    (h6 : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩)
    (hbase64 : base < 2 ^ 64) (hsafe : base + 32 < 2 ^ 64) :
    evalFCExpr p st baseAdd32Expr = some (.scalar (.int false 64 (base + 32))) := by
  have hbase := evalFC_baseLoc p h6
  have hlit : evalFCExpr p st (.intLit s Ty.u64 32) =
      some (.scalar (.int false 64 32)) :=
    evalFC_intLit p st Ty.u64 32 (.scalar (.int false 64 32)) (by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64])
  simpa only [baseAdd32Expr] using
    evalFC_binop p st Ty.u64 .add baseLocE (.intLit s Ty.u64 32)
      (.scalar (.int false 64 base)) (.scalar (.int false 64 32))
      (.scalar (.int false 64 (base + 32))) hbase hlit
      (sc_evalBin_add_u64 base 32 hsafe)

private theorem evalFC_condNextGe (p : Program) {st : State} {base next : Nat}
    (h6 : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩)
    (h11 : Env.lookup st.env 11 =
      some ⟨11, .scalar (.int false 64 next), .const⟩)
    (hbase64 : base < 2 ^ 64) (hsafe : base + 32 < 2 ^ 64) :
    evalFCExpr p st condNextGe =
      some (.scalar (.bool (decide (base + 32 ≤ next)))) := by
  have hnext := evalFC_nextLoc p h11
  have hb32 := evalFC_baseAdd32 p h6 hbase64 hsafe
  simpa only [condNextGe] using
    evalFC_binop p st Ty.bool .ge nextLocE baseAdd32Expr
      (.scalar (.int false 64 next)) (.scalar (.int false 64 (base + 32)))
      (.scalar (.bool (decide (base + 32 ≤ next)))) hnext hb32
      (evalBin_ge_u 64 next (base + 32))

private theorem evalFC_clearExpr (p : Program) {st : State} {base next : Nat}
    (h6 : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩)
    (h11 : Env.lookup st.env 11 =
      some ⟨11, .scalar (.int false 64 next), .const⟩)
    (hnext64 : next < 2 ^ 64) (hle : base ≤ next) (hdiff : next - base < 32) :
    evalFCExpr p st clearExpr =
      some (.scalar (.int false 5 (next - base))) := by
  have hbase := evalFC_baseLoc p h6
  have hnext := evalFC_nextLoc p h11
  have hsubE : evalFCExpr p st (.binop s Ty.u64 .sub nextLocE baseLocE) =
      some (.scalar (.int false 64 (next - base))) :=
    evalFC_binop p st Ty.u64 .sub nextLocE baseLocE
      (.scalar (.int false 64 next)) (.scalar (.int false 64 base))
      (.scalar (.int false 64 (next - base))) hnext hbase
      (evalBin_sub_u64 next base hnext64 hle)
  have hcastE : evalFCExpr p st
      (.cast s .intCast (Ty.int false 5)
        (.binop s Ty.u64 .sub nextLocE baseLocE)) =
      some (.scalar (.int false 5 (next - base))) :=
    evalFC_cast p st .intCast (Ty.int false 5)
      (.binop s Ty.u64 .sub nextLocE baseLocE)
      (.scalar (.int false 64 (next - base)))
      (.scalar (.int false 5 (next - base))) hsubE
      (evalCast_intCast_u5 (next - base) (by omega))
  simpa only [clearExpr] using hcastE

private theorem evalFC_maskMinusExpr (p : Program) {st : State} {mask : Nat}
    (h7 : Env.lookup st.env 7 = some ⟨7, maskVal mask, .var⟩)
    (hmask32 : mask < 2 ^ 32) (hne : mask ≠ 0) :
    evalFCExpr p st maskMinusExpr =
      some (.scalar (.int false 32 (mask &&& (mask - 1)))) := by
  have hmask := evalFC_maskLoc p h7
  have hlit : evalFCExpr p st (.intLit s Ty.u32 1) =
      some (.scalar (.int false 32 1)) :=
    evalFC_intLit p st Ty.u32 1 (.scalar (.int false 32 1)) (by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u32])
  have hsubE : evalFCExpr p st
      (.binop s Ty.u32 .sub maskLocE (.intLit s Ty.u32 1)) =
      some (.scalar (.int false 32 (mask - 1))) :=
    evalFC_binop p st Ty.u32 .sub maskLocE (.intLit s Ty.u32 1)
      (.scalar (.int false 32 mask)) (.scalar (.int false 32 1))
      (.scalar (.int false 32 (mask - 1))) hmask hlit
      (evalBin_sub_u32 mask 1 hmask32 (by omega))
  have handE : evalFCExpr p st
      (.binop s Ty.u32 .bitAnd maskLocE
        (.binop s Ty.u32 .sub maskLocE (.intLit s Ty.u32 1))) =
      some (.scalar (.int false 32 (mask &&& (mask - 1)))) :=
    evalFC_binop p st Ty.u32 .bitAnd maskLocE
      (.binop s Ty.u32 .sub maskLocE (.intLit s Ty.u32 1))
      (.scalar (.int false 32 mask)) (.scalar (.int false 32 (mask - 1)))
      (.scalar (.int false 32 (mask &&& (mask - 1)))) hmask hsubE
      (evalBin_bitAnd_u32 mask (mask - 1) hmask32 (by omega))
  simpa only [maskMinusExpr] using handE

private theorem evalFC_maskClearExpr (p : Program) {st : State} {mask clear : Nat}
    (h7 : Env.lookup st.env 7 = some ⟨7, maskVal mask, .var⟩)
    (h12 : Env.lookup st.env 12 =
      some ⟨12, .scalar (.int false 5 clear), .const⟩)
    (hmask32 : mask < 2 ^ 32) (hclear : clear < 32) :
    evalFCExpr p st maskClearExpr =
      some (.scalar (.int false 32 (mask &&& fcKeepFrom clear))) := by
  have hmask := evalFC_maskLoc p h7
  have hclearLoc := evalFC_clearLoc p h12
  have hpowlt : 2 ^ clear < 2 ^ 32 :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hclear
  have hpowpos : 1 ≤ 2 ^ clear := Nat.one_le_two_pow
  have hlit1 : evalFCExpr p st (.intLit s Ty.u32 1) =
      some (.scalar (.int false 32 1)) :=
    evalFC_intLit p st Ty.u32 1 (.scalar (.int false 32 1)) (by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u32])
  have hcast1 : evalFCExpr p st
      (.cast s .ascribe Ty.u32 (.intLit s Ty.u32 1)) =
      some (.scalar (.int false 32 1)) :=
    evalFC_cast p st .ascribe Ty.u32 (.intLit s Ty.u32 1)
      (.scalar (.int false 32 1)) (.scalar (.int false 32 1)) hlit1
      (evalCast_ascribe_u32 1 (by decide))
  have hcast5 : evalFCExpr p st
      (.cast s .ascribe Ty.u32 clearLocE) =
      some (.scalar (.int false 32 clear)) :=
    evalFC_cast p st .ascribe Ty.u32 clearLocE
      (.scalar (.int false 5 clear)) (.scalar (.int false 32 clear))
      hclearLoc (evalCast_ascribe_u5_u32 clear (by omega))
  have hshlmod : 2 ^ clear % 2 ^ 32 = 2 ^ clear :=
    Nat.mod_eq_of_lt hpowlt
  have hshlVal : evalBin .shl (.scalar (.int false 32 1))
      (.scalar (.int false 32 clear)) =
      .ok (.scalar (.int false 32 (2 ^ clear))) := by
    have h := evalBin_shl_u32 1 clear (by decide) hclear
    simpa [hshlmod] using h
  have hshl : evalFCExpr p st
      (.binop s Ty.u32 .shl
        (.cast s .ascribe Ty.u32 (.intLit s Ty.u32 1))
        (.cast s .ascribe Ty.u32 clearLocE)) =
      some (.scalar (.int false 32 (2 ^ clear))) :=
    evalFC_binop p st Ty.u32 .shl
      (.cast s .ascribe Ty.u32 (.intLit s Ty.u32 1))
      (.cast s .ascribe Ty.u32 clearLocE)
      (.scalar (.int false 32 1)) (.scalar (.int false 32 clear))
      (.scalar (.int false 32 (2 ^ clear))) hcast1 hcast5 hshlVal
  have hsub : evalFCExpr p st
      (.binop s Ty.u32 .sub
        (.binop s Ty.u32 .shl
          (.cast s .ascribe Ty.u32 (.intLit s Ty.u32 1))
          (.cast s .ascribe Ty.u32 clearLocE))
        (.intLit s Ty.u32 1)) =
      some (.scalar (.int false 32 (2 ^ clear - 1))) :=
    evalFC_binop p st Ty.u32 .sub
      (.binop s Ty.u32 .shl
        (.cast s .ascribe Ty.u32 (.intLit s Ty.u32 1))
        (.cast s .ascribe Ty.u32 clearLocE))
      (.intLit s Ty.u32 1)
      (.scalar (.int false 32 (2 ^ clear))) (.scalar (.int false 32 1))
      (.scalar (.int false 32 (2 ^ clear - 1))) hshl hlit1
      (evalBin_sub_u32 (2 ^ clear) 1 hpowlt hpowpos)
  have hnotEq : (2 ^ 32 - 1) - (2 ^ clear - 1) = 2 ^ 32 - 2 ^ clear := by omega
  have hnot : evalFCExpr p st
      (.unop s Ty.u32 .bitNot
        (.binop s Ty.u32 .sub
          (.binop s Ty.u32 .shl
            (.cast s .ascribe Ty.u32 (.intLit s Ty.u32 1))
            (.cast s .ascribe Ty.u32 clearLocE))
          (.intLit s Ty.u32 1))) =
      some (.scalar (.int false 32 (2 ^ 32 - 2 ^ clear))) := by
    have hu := evalUn_bitNot_u32 (2 ^ clear - 1) (by omega)
    rw [hnotEq] at hu
    exact evalFC_unop p st Ty.u32 .bitNot
      (.binop s Ty.u32 .sub
        (.binop s Ty.u32 .shl
          (.cast s .ascribe Ty.u32 (.intLit s Ty.u32 1))
          (.cast s .ascribe Ty.u32 clearLocE))
        (.intLit s Ty.u32 1))
      (.scalar (.int false 32 (2 ^ clear - 1)))
      (.scalar (.int false 32 (2 ^ 32 - 2 ^ clear))) hsub hu
  have hkeep : fcKeepFrom clear = 2 ^ 32 - 2 ^ clear := rfl
  have hfinal : evalFCExpr p st
      (.binop s Ty.u32 .bitAnd maskLocE
        (.unop s Ty.u32 .bitNot
          (.binop s Ty.u32 .sub
            (.binop s Ty.u32 .shl
              (.cast s .ascribe Ty.u32 (.intLit s Ty.u32 1))
              (.cast s .ascribe Ty.u32 clearLocE))
            (.intLit s Ty.u32 1)))) =
      some (.scalar (.int false 32 (mask &&& (2 ^ 32 - 2 ^ clear)))) :=
    evalFC_binop p st Ty.u32 .bitAnd maskLocE
      (.unop s Ty.u32 .bitNot
        (.binop s Ty.u32 .sub
          (.binop s Ty.u32 .shl
            (.cast s .ascribe Ty.u32 (.intLit s Ty.u32 1))
            (.cast s .ascribe Ty.u32 clearLocE))
          (.intLit s Ty.u32 1)))
      (.scalar (.int false 32 mask)) (.scalar (.int false 32 (2 ^ 32 - 2 ^ clear)))
      (.scalar (.int false 32 (mask &&& (2 ^ 32 - 2 ^ clear)))) hmask hnot
      (evalBin_bitAnd_u32 mask (2 ^ 32 - 2 ^ clear) hmask32 (by omega))
  simpa only [maskClearExpr, hkeep] using hfinal

private theorem evalFC_condCont (p : Program) {st : State} {mask : Nat} {a : Bool}
    (h7 : Env.lookup st.env 7 = some ⟨7, maskVal mask, .var⟩)
    (h10 : Env.lookup st.env 10 = some ⟨10, .scalar (.bool a), .var⟩)
    (hmask32 : mask < 2 ^ 32) :
    evalFCExpr p st condCont =
      some (.scalar (.bool ((!a) && decide (mask ≠ 0)))) := by
  have h10e := evalFC_advLoc p h10
  have h7e := evalFC_maskLoc p h7
  have hlit0 : evalFCExpr p st (.intLit s Ty.u32 0) =
      some (.scalar (.int false 32 0)) :=
    evalFC_intLit p st Ty.u32 0 (.scalar (.int false 32 0)) (by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u32])
  have hnot : evalFCExpr p st (.unop s Ty.bool .not advLocE) =
      some (.scalar (.bool (!a))) :=
    evalFC_unop p st Ty.bool .not advLocE (.scalar (.bool a))
      (.scalar (.bool (!a))) h10e (by simp [evalUn, Val.asBool?])
  have hne : evalFCExpr p st
      (.binop s Ty.bool .ne maskLocE (.intLit s Ty.u32 0)) =
      some (.scalar (.bool (decide (mask ≠ 0)))) :=
    evalFC_binop p st Ty.bool .ne maskLocE (.intLit s Ty.u32 0)
      (.scalar (.int false 32 mask)) (.scalar (.int false 32 0))
      (.scalar (.bool (decide (mask ≠ 0)))) h7e hlit0
      (evalBin_ne_u 32 mask 0)
  have hfinal := evalFC_binop p st Ty.bool .and
    (.unop s Ty.bool .not advLocE)
    (.binop s Ty.bool .ne maskLocE (.intLit s Ty.u32 0))
    (.scalar (.bool (!a))) (.scalar (.bool (decide (mask ≠ 0))))
    (.scalar (.bool ((!a) && decide (mask ≠ 0)))) hnot hne
    (sc_evalBin_and_bool (!a) (decide (mask ≠ 0)))
  simpa only [condCont] using hfinal

private theorem evalFC_posCtzExpr (p : Program) {st : State} {base mask : Nat}
    (h6 : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩)
    (h7 : Env.lookup st.env 7 = some ⟨7, maskVal mask, .var⟩)
    (hmask32 : mask < 2 ^ 32) (hne : mask ≠ 0)
    (hbaseadd : base + ctzNatAux mask 32 < 2 ^ 64) :
    evalFCExpr p st posCtzExpr =
      some (.scalar (.int false 64 (base + ctzNatAux mask 32))) := by
  have hbase := evalFC_baseLoc p h6
  have hmask := evalFC_maskLoc p h7
  have hctzlt : ctzNatAux mask 32 < 32 :=
    ctzNatAux_lt_of_pos_width mask 32 (by omega) hmask32
  have hof : Val.ofIntAt? (.int false 32) (ctzNatAux mask 32) =
      some (.scalar (.int false 32 (ctzNatAux mask 32))) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
    omega
  have hctzExpr : evalFCExpr p st (.builtin s Ty.u32 .ctz [maskLocE]) =
      some (.scalar (.int false 32 (ctzNatAux mask 32))) :=
    evalFC_ctz32 p st maskLocE mask
      (.scalar (.int false 32 (ctzNatAux mask 32)))
      hmask hne hmask32 hof
  have hasc := evalCast_ascribe_u32_u64 (ctzNatAux mask 32) (by omega)
  have hcastExpr : evalFCExpr p st
      (.cast s .ascribe Ty.u64
        (.builtin s Ty.u32 .ctz [maskLocE])) =
      some (.scalar (.int false 64 (ctzNatAux mask 32))) :=
    evalFC_cast p st .ascribe Ty.u64 (.builtin s Ty.u32 .ctz [maskLocE])
      (.scalar (.int false 32 (ctzNatAux mask 32)))
      (.scalar (.int false 64 (ctzNatAux mask 32))) hctzExpr hasc
  have hfinal := evalFC_binop p st Ty.u64 .add baseLocE
    (.cast s .ascribe Ty.u64 (.builtin s Ty.u32 .ctz [maskLocE]))
    (.scalar (.int false 64 base)) (.scalar (.int false 64 (ctzNatAux mask 32)))
    (.scalar (.int false 64 (base + ctzNatAux mask 32))) hbase hcastExpr
    (sc_evalBin_add_u64 base (ctzNatAux mask 32) hbaseadd)
  simpa only [posCtzExpr] using hfinal

private theorem evalFC_guardBase (p : Program) {st : State} {base n : Nat}
    (h6 : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩)
    (h5 : Env.lookup st.env 5 = some ⟨5, nVal n, .const⟩)
    (hbase64 : base < 2 ^ 64) (hsafe : base + 32 < 2 ^ 64) :
    evalFCExpr p st guardBase =
      some (.scalar (.bool (decide (n < base + 32)))) := by
  have hb32 := evalFC_baseAdd32 p h6 hbase64 hsafe
  have hnE : evalFCExpr p st (.local s 5 Ty.u64) =
      some (.scalar (.int false 64 n)) := by
    simp [evalFCExpr, s, h5, nVal]
  have hfinal := evalFC_binop p st Ty.bool .gt baseAdd32Expr (.local s 5 Ty.u64)
    (.scalar (.int false 64 (base + 32))) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (n < base + 32)))) hb32 hnE
    (evalBin_gt_u 64 (base + 32) n)
  simpa only [guardBase] using hfinal

private theorem evalFC_condMaskZero (p : Program) {st : State} {mask : Nat}
    (h7 : Env.lookup st.env 7 = some ⟨7, maskVal mask, .var⟩) :
    evalFCExpr p st condMaskZero =
      some (.scalar (.bool (decide (mask = 0)))) := by
  have h7e := evalFC_maskLoc p h7
  have hlit0 : evalFCExpr p st (.intLit s Ty.u32 0) =
      some (.scalar (.int false 32 0)) :=
    evalFC_intLit p st Ty.u32 0 (.scalar (.int false 32 0)) (by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u32])
  have hfinal := evalFC_binop p st Ty.bool .eq maskLocE (.intLit s Ty.u32 0)
    (.scalar (.int false 32 mask)) (.scalar (.int false 32 0))
    (.scalar (.bool (decide (mask = 0)))) h7e hlit0 (evalBin_eq_u 32 mask 0)
  simpa only [condMaskZero] using hfinal

private theorem evalFC_ptrAddrExpr (p : Program) {st : State} {base : Nat}
    (h4 : Env.lookup st.env 4 = some ⟨4, docVal, .const⟩)
    (h6 : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩)
    (hbase64 : base < 2 ^ 64) :
    evalFCExpr p st ptrAddrExpr = some (.manyPtr (fcPtrAt base) Ty.u8) := by
  have hdoc : evalFCExpr p st docLocE = some docVal :=
    evalFC_local p st 4 docTy ⟨4, docVal, .const⟩ h4
  have hbase := evalFC_baseLoc p h6
  have hcast1 : evalFCExpr p st (.cast s .intCast Ty.u64 baseLocE) =
      some (.scalar (.int false 64 base)) :=
    evalFC_cast p st .intCast Ty.u64 baseLocE (.scalar (.int false 64 base))
      (.scalar (.int false 64 base)) hbase (evalCast_intCast_u64 base hbase64)
  have hcast2 : evalFCExpr p st
      (.cast s .ascribe Ty.u64 (.cast s .intCast Ty.u64 baseLocE)) =
      some (.scalar (.int false 64 base)) :=
    evalFC_cast p st .ascribe Ty.u64 (.cast s .intCast Ty.u64 baseLocE)
      (.scalar (.int false 64 base)) (.scalar (.int false 64 base))
      hcast1 (evalCast_ascribe_u64 base hbase64)
  have hfinal := evalFC_binop p st docTy .add docLocE
    (.cast s .ascribe Ty.u64 (.cast s .intCast Ty.u64 baseLocE))
    docVal (.scalar (.int false 64 base)) (.manyPtr (fcPtrAt base) Ty.u8)
    hdoc hcast2 (evalBin_add_ptr_doc base hbase64)
  simpa only [ptrAddrExpr] using hfinal

private theorem evalFC_maskCallArg (p : Program) {st : State}
    {pbytes : Nat → UInt8} {n i0 base : Nat} {loc : LocalId}
    (hloc : Env.lookup st.env loc =
      some ⟨loc, .manyPtr (fcPtrAt base) Ty.u8, .const⟩)
    (hheap : st.heap = parserDocHeap pbytes n i0)
    (hbound : base + 32 ≤ n) :
    evalFCExpr p st (maskCallArg loc) = some (.vector Ty.u8 (fcLanes pbytes base)) := by
  have hlocE : evalFCExpr p st (.local s loc (Ty.manyPtr true Ty.u8)) =
      some (.manyPtr (fcPtrAt base) Ty.u8) :=
    evalFC_local p st loc (Ty.manyPtr true Ty.u8)
      ⟨loc, .manyPtr (fcPtrAt base) Ty.u8, .const⟩ hloc
  have hcast1 : evalFCExpr p st
      (.cast s .ptrCast (.ptr true (.vector 32 Ty.u8))
        (.local s loc (Ty.manyPtr true Ty.u8))) =
      some (.singlePtr (fcVecPtr base) (.vector 32 Ty.u8)) :=
    evalFC_cast p st .ptrCast (.ptr true (.vector 32 Ty.u8))
      (.local s loc (Ty.manyPtr true Ty.u8))
      (.manyPtr (fcPtrAt base) Ty.u8)
      (.singlePtr (fcVecPtr base) (.vector 32 Ty.u8)) hlocE
      (evalCast_ptrCast_vec32_base base)
  have hcast2 : evalFCExpr p st
      (.cast s .ascribe (.ptr true (.vector 32 Ty.u8))
        (.cast s .ptrCast (.ptr true (.vector 32 Ty.u8))
          (.local s loc (Ty.manyPtr true Ty.u8)))) =
      some (.singlePtr (fcVecPtr base) (.vector 32 Ty.u8)) :=
    evalFC_cast p st .ascribe (.ptr true (.vector 32 Ty.u8))
      (.cast s .ptrCast (.ptr true (.vector 32 Ty.u8))
        (.local s loc (Ty.manyPtr true Ty.u8)))
      (.singlePtr (fcVecPtr base) (.vector 32 Ty.u8))
      (.singlePtr (fcVecPtr base) (.vector 32 Ty.u8)) hcast1
      (evalCast_ascribe_vec32Ptr_base base)
  have hread : PtrOps.readElem? (fcVecPtr base) (.vector 32 Ty.u8) st.heap =
      .ok (.vector Ty.u8 (fcLanes pbytes base)) := by
    rw [hheap]
    simp [PtrOps.readElem?, fcReadVec pbytes n i0 base hbound]
  have hfinal := evalFC_deref_single p st (.vector 32 Ty.u8)
    (.cast s .ascribe (.ptr true (.vector 32 Ty.u8))
      (.cast s .ptrCast (.ptr true (.vector 32 Ty.u8))
        (.local s loc (Ty.manyPtr true Ty.u8))))
    (fcVecPtr base) (.vector 32 Ty.u8)
    (.vector Ty.u8 (fcLanes pbytes base)) hcast2 hread
  simpa only [maskCallArg] using hfinal

/-! ## Machine evaluation of the named expressions -/

macro "fc_depth" : tactic =>
 `(tactic| (simp only [fcExprDepth, s, docLocE, baseLocE, maskLocE, posLocE,
 advLocE, nextLocE, clearLocE, docFieldExpr, nFieldExpr, cExpr, condQuote,
 condBack, nextExpr, baseAdd32Expr, condNextGe, clearExpr, maskClearExpr,
 maskMinusExpr, condCont, posCtzExpr, condAdvance, guardBase, condMaskZero,
 ptrAddrExpr, maskCallArg, maskCallExpr, List.foldr]; omega))

private theorem fc_run_expr (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (e : Expr) (v : Val)
    (hfuel : 100 ≤ fuel) (hd : fcExprDepth e ≤ 100)
    (he : evalFCExpr p st e = some v) :
    runTask p o fuel (.expr st e) = .ev (.ok v st) :=
  fc_expr_eval p o fuel e st v (Nat.le_trans hd hfuel) he

private theorem run_maskCallExpr (p : Program) (o : ExternOracle)
    (hfunc : p.func? 2 = some specialMaskId2Func)
    {st : State} {pbytes : Nat → UInt8} {n i0 base : Nat} {loc : LocalId}
    (hloc : Env.lookup st.env loc =
      some ⟨loc, .manyPtr (fcPtrAt base) Ty.u8, .const⟩)
    (hheap : st.heap = parserDocHeap pbytes n i0)
    (hbound : base + 32 ≤ n)
    (fuel : Nat) (hfuel : 120 ≤ fuel) :
    runTask p o fuel (.expr st (maskCallExpr loc)) =
      .ev (.ok (.scalar (.int false 32 (fcBlockMask pbytes base))) st) := by
  let v : Nat → UInt8 := fun i => pbytes (base + i)
  let argVal : Val := .vector Ty.u8 (fcLanes pbytes base)
  have hargVal : specialMaskArg v = argVal := rfl
  have hargEval : evalFCExpr p st (maskCallArg loc) = some argVal :=
    evalFC_maskCallArg p hloc hheap hbound
  have hargRun : runTask p o (fuel - 2) (.expr st (maskCallArg loc)) =
      .ev (.ok argVal st) := by
    have hd : fcExprDepth (maskCallArg loc) ≤ 100 := by fc_depth
    exact fc_expr_eval p o (fuel - 2) (maskCallArg loc) st argVal
      (Nat.le_trans hd (by omega)) hargEval
  have hnil : runTask p o (fuel - 2) (.args st []) = .evArgs (.ok [] st) := by
    simpa [show fuel - 3 + 1 = fuel - 2 by omega] using
      runTask_args_nil p o (fuel - 3) st
  have hargs : runTask p o (fuel - 1) (.args st [maskCallArg loc]) =
      .evArgs (.ok [argVal] st) := by
    simpa [show fuel - 2 + 1 = fuel - 1 by omega] using
      runTask_args_cons p o (fuel - 2) st (maskCallArg loc) []
        argVal st [] st hargRun hnil
  have hcallTask : runTask p o (fuel - 1)
      (.call 2 [argVal] st) =
      .run (.ok (.scalar (.int false 32 (fcBlockMask pbytes base))) st) := by
    have h := specialMaskFunc_call_denotation p o 2 specialMaskId2Func
      hfunc rfl rfl rfl v st (fuel - 1) (by omega)
    simpa [v, argVal, hargVal, fcBlockMask] using h
  have hcallRun : (runTask p o (fuel - 1)
      (.call 2 [argVal] st)).asRun =
      .ok (.scalar (.int false 32 (fcBlockMask pbytes base))) st := by
    rw [hcallTask]
    rfl
  rw [show fuel = (fuel - 1) + 1 by omega, runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asEval, maskCallExpr, hargs, hcallRun]

private theorem run_tailCallExpr (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hglob : p.globals = tailCloseGlobals)
    {st : State} {pbytes : Nat → UInt8} {n i0 base : Nat}
    (hheap : st.heap = parserDocHeap pbytes n i0)
    (hnext : st.nextAlloc = 0)
    (hself : Env.lookup st.env 0 = some ⟨0, fcSelfVal, .const⟩)
    (hbaseLoc : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩)
    (hn2 : n + 2 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hbase64 : base < 2 ^ 64)
    (fuel : Nat) (hfuel : n + 500 ≤ fuel) :
    runTask p o fuel (.expr st tailCallExpr) =
      match tailCloseModel pbytes n base with
      | some q =>
          .ev (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
            { st with heap := parserDocHeap pbytes n i0 })
      | none =>
          .ev (.ok (.err tailCloseRetTy refusedCode)
            { st with heap := tailCloseFailHeap pbytes n i0 }) := by
  let selfArg : Val := .singlePtr parserPtr parserTy
  let baseArg : Val := .scalar (.int false 64 base)
  have hselfArg : fcSelfVal = selfArg := rfl
  have hbaseArg : baseVal base = baseArg := rfl
  have hselfExpr : runTask p o (fuel - 2) (.expr st (.local s 0 fcParserTy)) =
      .ev (.ok selfArg st) := by
    have h := runTask_expr_local p o (fuel - 3) st s 0 fcParserTy
      ⟨0, fcSelfVal, .const⟩ hself
    simpa [selfArg, hselfArg, show fuel - 3 + 1 = fuel - 2 by omega] using h
  have hbaseExpr : runTask p o (fuel - 3) (.expr st baseLocE) =
      .ev (.ok baseArg st) := by
    have h := runTask_expr_local p o (fuel - 4) st s 6 Ty.u64
      ⟨6, baseVal base, .var⟩ hbaseLoc
    simpa [baseLocE, baseArg, hbaseArg,
      show fuel - 4 + 1 = fuel - 3 by omega] using h
  have hnil : runTask p o (fuel - 3) (.args st []) = .evArgs (.ok [] st) := by
    simpa [show fuel - 4 + 1 = fuel - 3 by omega] using
      runTask_args_nil p o (fuel - 4) st
  have hargs1 : runTask p o (fuel - 2) (.args st [baseLocE]) =
      .evArgs (.ok [baseArg] st) := by
    simpa [show fuel - 3 + 1 = fuel - 2 by omega] using
      runTask_args_cons p o (fuel - 3) st baseLocE [] baseArg st [] st
        hbaseExpr hnil
  have hargs : runTask p o (fuel - 1)
      (.args st [.local s 0 fcParserTy, baseLocE]) =
      .evArgs (.ok [selfArg, baseArg] st) := by
    simpa [show fuel - 2 + 1 = fuel - 1 by omega] using
      runTask_args_cons p o (fuel - 2) st (.local s 0 fcParserTy)
        [baseLocE] selfArg st [baseArg] st hselfExpr hargs1
  have hcallTask : runTask p o (fuel - 1)
      (.call 1 [selfArg, baseArg] st) =
      match tailCloseModel pbytes n base with
      | some q =>
          .run (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
            { st with heap := parserDocHeap pbytes n i0 })
      | none =>
          .run (.ok (.err tailCloseRetTy refusedCode)
            { st with heap := tailCloseFailHeap pbytes n i0 }) := by
    cases hm : tailCloseModel pbytes n base with
    | some q =>
        have h := tailCloseFunc_call_denotation p o hlayout hfunc0 hfunc1 hglob
          pbytes n i0 base hn2 hbase64 hi0 st hheap hnext (fuel - 1) (by omega)
        simpa [hm, baseArg] using h
    | none =>
        have h := tailCloseFunc_call_denotation p o hlayout hfunc0 hfunc1 hglob
          pbytes n i0 base hn2 hbase64 hi0 st hheap hnext (fuel - 1) (by omega)
        simpa [hm, baseArg] using h
  have hcallRun :
      (runTask p o (fuel - 1) (.call 1 [selfArg, baseArg] st)).asRun =
      match tailCloseModel pbytes n base with
      | some q => .ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
          { st with heap := parserDocHeap pbytes n i0 }
      | none => .ok (.err tailCloseRetTy refusedCode)
          { st with heap := tailCloseFailHeap pbytes n i0 } := by
    rw [hcallTask]
    cases hm : tailCloseModel pbytes n base <;> simp [hm, TaskRes.asRun]
  have hexpr : runTask p o fuel
      (.expr st (.call s 1 (Ty.errorUnion [0, 1, 2, 3] (Ty.int false 64))
        [.local s 0 fcParserTy, baseLocE])) =
      match tailCloseModel pbytes n base with
      | some q =>
          .ev (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
            { st with heap := parserDocHeap pbytes n i0 })
      | none =>
          .ev (.ok (.err tailCloseRetTy refusedCode)
            { st with heap := tailCloseFailHeap pbytes n i0 }) := by
    rw [show fuel = (fuel - 1) + 1 by omega, runTask.eq_def]
    cases hm : tailCloseModel pbytes n base <;>
      simp [hm, argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcallRun]
  simpa only [tailCallExpr] using hexpr

/-! ## Mask and trailing-zero algebra -/

private theorem fcKeepFrom_testBit (off j : Nat) (hoff : off ≤ 32) :
    Nat.testBit (fcKeepFrom off) j = decide (off ≤ j ∧ j < 32) := by
  unfold fcKeepFrom
  have hpow : 2 ^ 32 = 2 ^ (32 - off) * 2 ^ off := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hoff]
  have hprod : 2 ^ 32 - 2 ^ off = (2 ^ (32 - off) - 1) * 2 ^ off := by
    rw [hpow, Nat.sub_mul, Nat.one_mul]
  rw [hprod, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h1 : off ≤ j
  · have hiff : j - off < 32 - off ↔ j < 32 := by omega
    by_cases h2 : j < 32 <;> simp [h1, h2, hiff]
  · simp [h1]

private theorem fcKeepFrom_and {a b : Nat} (hab : a ≤ b) (hb : b ≤ 32) :
    fcKeepFrom a &&& fcKeepFrom b = fcKeepFrom b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, fcKeepFrom_testBit a j (by omega),
    fcKeepFrom_testBit b j hb]
  by_cases h1 : b ≤ j
  · have haj : a ≤ j := Nat.le_trans hab h1
    by_cases h2 : j < 32 <;> simp [h1, h2, haj]
  · simp [h1]

private theorem ctzNatAux_testBit_spec (n k : Nat) (hpos : 0 < n) (hlt : n < 2 ^ k) :
    Nat.testBit n (ctzNatAux n k) = true ∧
    ∀ j, j < ctzNatAux n k → Nat.testBit n j = false := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      by_cases hodd : n % 2 = 1
      · simp only [ctzNatAux, if_pos hodd]
        constructor
        · rw [Nat.testBit_zero, hodd]; rfl
        · intro j hj; omega
      · have hmod : n % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one n with h | h
          · exact h
          · exact absurd h hodd
        have hdec := Nat.div_add_mod n 2
        have hn2pos : 0 < n / 2 := by omega
        have hn2lt : n / 2 < 2 ^ k := by
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow] at hlt
          omega
        have hih := ih (n / 2) hn2pos hn2lt
        have hctz : ctzNatAux n (k + 1) = 1 + ctzNatAux (n / 2) k := by
          simp [ctzNatAux, if_neg hodd]
        rw [hctz]
        constructor
        · rw [show 1 + ctzNatAux (n / 2) k = ctzNatAux (n / 2) k + 1 by omega,
            Nat.testBit_succ]
          exact hih.1
        · intro j hj
          cases j with
          | zero =>
              rw [Nat.testBit_zero, hmod]; rfl
          | succ j' =>
              have hj' : j' < ctzNatAux (n / 2) k := by omega
              rw [Nat.testBit_succ]
              exact hih.2 j' hj'

private theorem fcCtz_mask_eq (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 32) :
    n &&& fcKeepFrom (ctzNatAux n 32) = n := by
  have hspec := ctzNatAux_testBit_spec n 32 hpos hlt
  have hc_lt : ctzNatAux n 32 < 32 := ctzNatAux_lt_of_pos_width n 32 hpos hlt
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, fcKeepFrom_testBit (ctzNatAux n 32) j (by omega)]
  by_cases hj32 : j < 32
  · by_cases hjlt : j < ctzNatAux n 32
    · have hfalse := hspec.2 j hjlt
      simp [hfalse, hj32, hjlt]
    · have hge : ctzNatAux n 32 ≤ j := Nat.le_of_not_gt hjlt
      simp [hge, hj32]
  · have hfalse : Nat.testBit n j = false := by
      apply Nat.testBit_lt_two_pow
      calc n < 2 ^ 32 := hlt
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj32)
    simp [hj32, hfalse]

private theorem fcCtz_mask_reduce (block k : Nat) (hk : k ≤ 32)
    (hmask : block &&& fcKeepFrom k ≠ 0) :
    let c := ctzNatAux (block &&& fcKeepFrom k) 32
    block &&& fcKeepFrom k = block &&& fcKeepFrom c := by
  intro c
  have hkeeplt : fcKeepFrom k < 2 ^ 32 := by
    unfold fcKeepFrom
    have hpos := Nat.two_pow_pos k
    have hle : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
    omega
  have hmasklt : block &&& fcKeepFrom k < 2 ^ 32 := by
    simpa using Nat.and_lt_two_pow block (y := fcKeepFrom k) (n := 32) hkeeplt
  have hmaskpos : 0 < block &&& fcKeepFrom k := Nat.pos_of_ne_zero hmask
  have hc_lt : c < 32 := ctzNatAux_lt_of_pos_width _ 32 hmaskpos hmasklt
  have hspec := ctzNatAux_testBit_spec (block &&& fcKeepFrom k) 32 hmaskpos hmasklt
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj32 : j < 32
  · by_cases hjlt : j < c
    · have hmfalse : (block &&& fcKeepFrom k).testBit j = false := hspec.2 j hjlt
      rw [Nat.testBit_and] at hmfalse
      rw [Nat.testBit_and, Nat.testBit_and, hmfalse,
        fcKeepFrom_testBit c j (by omega)]
      have hnot : ¬ (c ≤ j ∧ j < 32) := by omega
      rw [decide_eq_false hnot, Bool.and_false]
    · have hge : c ≤ j := Nat.le_of_not_gt hjlt
      have hck : k ≤ c := by
        by_cases hkc : k ≤ c
        · exact hkc
        · exfalso
          have hclt : c < k := Nat.lt_of_not_le hkc
          have hbitc := hspec.1
          rw [Nat.testBit_and, fcKeepFrom_testBit k c hk] at hbitc
          have hdecf : decide (k ≤ c ∧ c < 32) = false := by
            exact decide_eq_false (fun h => hkc h.1)
          rw [hdecf] at hbitc
          simp at hbitc
      have hkeepk : Nat.testBit (fcKeepFrom k) j = true := by
        rw [fcKeepFrom_testBit k j hk]
        simp [Nat.le_trans hck hge, hj32]
      have hkeepc : Nat.testBit (fcKeepFrom c) j = true := by
        rw [fcKeepFrom_testBit c j (by omega)]
        simp [hge, hj32]
      rw [Nat.testBit_and, Nat.testBit_and, hkeepk, hkeepc]
  · have hLfalse : (block &&& fcKeepFrom k).testBit j = false := by
      rw [Nat.testBit_and, fcKeepFrom_testBit k j hk]
      simp [hj32]
    have hRfalse : (block &&& fcKeepFrom c).testBit j = false := by
      rw [Nat.testBit_and, fcKeepFrom_testBit c j (by omega)]
      simp [hj32]
    rw [hLfalse, hRfalse]

private theorem fcTestBit_mod_eq (x j K : Nat) (hj : j < K) :
    (x % 2 ^ K).testBit j = x.testBit j := by
  rw [Nat.testBit_mod_two_pow]
  simp [hj]

private theorem fcMask_sub_one_aux (n off : Nat)
    (hbit : n.testBit off = true)
    (hlow : ∀ k, k < off → n.testBit k = false) :
    (n % 2 ^ (off + 1) = 2 ^ off) ∧
    ((n - 1) / 2 ^ (off + 1) = n / 2 ^ (off + 1)) ∧
    ((n - 1) % 2 ^ (off + 1) = 2 ^ off - 1) := by
  have hrem : n % 2 ^ (off + 1) = 2 ^ off := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases hi : i < off + 1
    · by_cases hie : i = off
      · subst hie
        simp [hbit]
      · have hilt : i < off := by omega
        have hf := hlow i hilt
        simp [hi, hf, hie, Ne.symm hie]
    · have hne : i ≠ off := by omega
      simp [hi, hne, Ne.symm hne]
  have hdec := Nat.div_add_mod n (2 ^ (off + 1))
  let q := n / 2 ^ (off + 1)
  let P := 2 ^ (off + 1)
  have hneq : n = q * P + 2 ^ off := by
    dsimp [q, P]
    rw [hrem] at hdec
    rw [Nat.mul_comm] at hdec
    exact hdec.symm
  have hPpos : 0 < P := Nat.two_pow_pos (off + 1)
  have hlowlt : 2 ^ off - 1 < P := by
    dsimp [P]
    rw [Nat.pow_succ]
    have hpos := Nat.two_pow_pos off
    omega
  have hone : 1 ≤ 2 ^ off := Nat.one_le_two_pow
  have hn1eq : n - 1 = q * P + (2 ^ off - 1) := by
    rw [hneq, Nat.add_sub_assoc hone]
  have hn1div : (n - 1) / P = q := by
    rw [hn1eq, hn1eq] at *
    rw [Nat.mul_comm q P, Nat.mul_add_div hPpos q (2 ^ off - 1),
      Nat.div_eq_of_lt hlowlt, Nat.add_zero]
  have hn1rem : (n - 1) % P = 2 ^ off - 1 := by
    rw [hn1eq]
    have hcomm : q * P + (2 ^ off - 1) = (2 ^ off - 1) + P * q := by
      rw [Nat.add_comm, Nat.mul_comm q P]
    rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlowlt]
  exact ⟨hrem, hn1div, hn1rem⟩

private theorem fcMask_sub_one_testBit (n off j : Nat)
    (hbit : n.testBit off = true)
    (hlow : ∀ k, k < off → n.testBit k = false) :
    (n &&& (n - 1)).testBit j =
      if j ≤ off then false else n.testBit j := by
  have haux := fcMask_sub_one_aux n off hbit hlow
  rcases haux with ⟨hnrem, hn1div, hn1rem⟩
  by_cases hle : j ≤ off
  · rw [if_pos hle, Nat.testBit_and]
    by_cases hlt : j < off
    · have hf := hlow j hlt
      simp [hf]
    · have hjeq : j = off := by omega
      subst hjeq
      have hn1bit : (n - 1).testBit j = false := by
        have hm := fcTestBit_mod_eq (n - 1) j (j + 1) (by omega)
        have hremj : (n - 1) % 2 ^ (j + 1) = 2 ^ j - 1 := by
          simpa using hn1rem
        rw [← hm, hremj, Nat.testBit_two_pow_sub_one]
        simp
      simp [hbit, hn1bit]
  · rw [if_neg hle]
    have hge : off + 1 ≤ j := by omega
    have hmod : (n - 1).testBit j = n.testBit j := by
      have htest : ∀ x : Nat, x.testBit j =
          (x / 2 ^ (off + 1)).testBit (j - (off + 1)) := by
        intro x
        have := Nat.testBit_add x (j - (off + 1)) (off + 1)
        rwa [show j - (off + 1) + (off + 1) = j by omega] at this
      rw [htest (n - 1), htest n, hn1div]
    rw [Nat.testBit_and, hmod]
    simp

private theorem fcMask_clear_control (block mask off : Nat)
    (hmasklt : mask < 2 ^ 32)
    (hbit : mask.testBit off = true)
    (hlow : ∀ k, k < off → mask.testBit k = false)
    (hblock : mask = block &&& fcKeepFrom off) (hofflt : off < 32) :
    mask &&& (mask - 1) = block &&& fcKeepFrom (off + 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [fcMask_sub_one_testBit mask off j hbit hlow]
  by_cases hle : j ≤ off
  · rw [if_pos hle, Nat.testBit_and, fcKeepFrom_testBit (off + 1) j (by omega)]
    have hnot : ¬ (off + 1 ≤ j ∧ j < 32) := by omega
    rw [decide_eq_false hnot, Bool.and_false]
  · rw [if_neg hle, Nat.testBit_and, fcKeepFrom_testBit (off + 1) j (by omega)]
    have hge : off + 1 ≤ j := by omega
    by_cases hj32 : j < 32
    · rw [hblock, Nat.testBit_and, fcKeepFrom_testBit off j (by omega)]
      have hoffj : off ≤ j := by omega
      simp [hge, hj32, hoffj]
    · have hmfalse : mask.testBit j = false := by
        apply Nat.testBit_lt_two_pow
        calc mask < 2 ^ 32 := hmasklt
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj32)
      simp [hge, hj32, hmfalse]

private theorem fcMask_clear_escape (block mask off clear : Nat)
    (hblock : mask = block &&& fcKeepFrom off)
    (hoff : off ≤ clear) (hclear : clear ≤ 32) :
    mask &&& fcKeepFrom clear = block &&& fcKeepFrom clear := by
  rw [hblock, Nat.and_assoc, fcKeepFrom_and hoff hclear]

/-! ## Block-mask bits and the closing-quote model -/

private def fcSumPow (u : Nat -> Bool) (n : Nat) : Nat :=
  ((List.range n).map fun i => if u i then 2 ^ i else 0).sum

private theorem fcSumPow_step (u : Nat -> Bool) (n : Nat) :
    fcSumPow u (n + 1) = fcSumPow u n + (if u n then 2 ^ n else 0) := by
  unfold fcSumPow
  rw [List.range_succ, List.map_append, List.sum_append]
  rfl

private theorem fcSumPow_lt (u : Nat -> Bool) (n : Nat) :
    fcSumPow u n ≤ 2 ^ n - 1 := by
  induction n with
  | zero => simp [fcSumPow]
  | succ n ih =>
      rw [fcSumPow_step]
      have hterm : (if u n then 2 ^ n else 0) ≤ 2 ^ n := by
        by_cases h : u n <;> simp [h]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]; omega
      have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hsub : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 2 ^ n := by
        rw [hpow]; omega
      omega

private theorem fcSumPow_testBit (u : Nat -> Bool) (k n : Nat) (hk : k < n) :
    Nat.testBit (fcSumPow u n) k = u k := by
  induction n with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = k
      · rw [hm]
        rw [fcSumPow_step]
        have hx : fcSumPow u k < 2 ^ k := by
          have hle := fcSumPow_lt u k
          have hpos := Nat.two_pow_pos k
          omega
        by_cases huk : u k = true
        · rw [if_pos huk, Nat.add_comm]
          rw [Nat.testBit_two_pow_add_eq]
          have hfalse : Nat.testBit (fcSumPow u k) k = false :=
            Nat.testBit_lt_two_pow hx
          rw [hfalse, huk]
          rfl
        · have huf : u k = false := by cases h : u k <;> simp_all
          rw [if_neg (by simp [huf])]
          rw [Nat.testBit_lt_two_pow (by simpa using hx)]
          exact huf.symm
      · have hkm : k < m := by omega
        have hih := ih hkm
        rw [fcSumPow_step]
        cases h : u m
        · simp [h, hih]
        · simp only [if_true]
          rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hkm, hih]

private theorem specialMaskModel_testBit (v : Nat -> UInt8) (i : Nat) (hi : i < 32) :
    Nat.testBit (specialMaskModel v) i =
      decide ((v i).toNat = 0x22 ∨ (v i).toNat = 0x5C ∨ (v i).toNat < 0x20) := by
  let u : Nat -> Bool := fun j =>
    decide ((v j).toNat = 0x22 ∨ (v j).toNat = 0x5C ∨ (v j).toNat < 0x20)
  have hmodel : specialMaskModel v = fcSumPow u 32 := by
    unfold specialMaskModel fcSumPow u
    congr 1
    apply List.map_congr_left
    intro j hj
    by_cases h : (v j).toNat = 0x22 ∨ (v j).toNat = 0x5C ∨ (v j).toNat < 0x20
    · simp [h]
    · simp [h]
  rw [hmodel]
  exact fcSumPow_testBit u i 32 hi

private theorem fcBlockMask_testBit (pbytes : Nat -> UInt8) (base i : Nat) (hi : i < 32) :
    Nat.testBit (fcBlockMask pbytes base) i =
      decide ((pbytes (base + i)).toNat = 0x22 ∨
        (pbytes (base + i)).toNat = 0x5C ∨
        (pbytes (base + i)).toNat < 0x20) := by
  exact specialMaskModel_testBit (fun j => pbytes (base + j)) i hi

private theorem fcBlockMask_zero_safe (pbytes : Nat -> UInt8) (base i : Nat)
    (hi : i < 32) (hzero : fcBlockMask pbytes base = 0) :
    pbytes (base + i) ≠ 0x22 ∧ pbytes (base + i) ≠ 0x5C := by
  have hbit0 : Nat.testBit (fcBlockMask pbytes base) i = false := by
    rw [hzero]
    exact Nat.testBit_lt_two_pow (Nat.two_pow_pos i)
  rw [fcBlockMask_testBit pbytes base i hi] at hbit0
  have hcond : ¬ ((pbytes (base + i)).toNat = 0x22 ∨
      (pbytes (base + i)).toNat = 0x5C ∨
      (pbytes (base + i)).toNat < 0x20) := of_decide_eq_false hbit0
  constructor
  · intro hq
    have : (pbytes (base + i)).toNat = 0x22 := by rw [hq]; rfl
    exact hcond (Or.inl this)
  · intro hb
    have : (pbytes (base + i)).toNat = 0x5C := by rw [hb]; rfl
    exact hcond (Or.inr (Or.inl this))

private theorem tailCloseModelAux_eq_of_bound (pbytes : Nat -> UInt8) (n : Nat) :
    ∀ (fm1 : Nat) (j fm2 : Nat),
      n - j + 1 ≤ fm1 → n - j + 1 ≤ fm2 →
      tailCloseModelAux pbytes n fm1 j = tailCloseModelAux pbytes n fm2 j := by
  intro fm1
  induction fm1 with
  | zero => intro j fm2 h1 h2; omega
  | succ fm1 ih =>
      intro j fm2 h1 h2
      have hfm2 : 1 ≤ fm2 := by omega
      obtain ⟨fm2', rfl⟩ : ∃ fm2', fm2 = fm2' + 1 := ⟨fm2 - 1, by omega⟩
      by_cases hj : j < n
      · by_cases hq : pbytes j = 0x22
        · simp [tailCloseModelAux, hj, hq]
        · by_cases hb : pbytes j = 0x5C
          · simp only [tailCloseModelAux, if_pos hj, if_neg hq, if_pos hb]
            apply ih (j + 2) fm2'
            · have hn := Nat.le_refl (n - (j + 2) + 1)
              omega
            · omega
          · simp only [tailCloseModelAux, if_pos hj, if_neg hq, if_neg hb]
            apply ih (j + 1) fm2'
            · omega
            · omega
      · simp [tailCloseModelAux, hj]

private theorem tailCloseModel_ge (pbytes : Nat -> UInt8) (n start : Nat)
    (hge : n ≤ start) : tailCloseModel pbytes n start = none := by
  unfold tailCloseModel
  simp [tailCloseModelAux, show ¬ start < n by omega]

private theorem tailCloseModel_quote (pbytes : Nat -> UInt8) (n start : Nat)
    (hlt : start < n) (hq : pbytes start = 0x22) :
    tailCloseModel pbytes n start = some start := by
  unfold tailCloseModel
  simp [tailCloseModelAux, hlt, hq]

private theorem tailCloseModel_other (pbytes : Nat -> UInt8) (n start : Nat)
    (hlt : start < n) (hq : pbytes start ≠ 0x22) (hb : pbytes start ≠ 0x5C) :
    tailCloseModel pbytes n start = tailCloseModel pbytes n (start + 1) := by
  unfold tailCloseModel
  have hstep : tailCloseModelAux pbytes n (n - start + 1) start =
      tailCloseModelAux pbytes n (n - (start + 1) + 1) (start + 1) := by
    have hneed : n - (start + 1) + 1 = n - start := by omega
    rw [hneed]
    simp [tailCloseModelAux, hlt, hq, hb]
  rw [hstep]

private theorem tailCloseModel_backslash (pbytes : Nat -> UInt8) (n start : Nat)
    (hlt : start < n) (hb : pbytes start = 0x5C) :
    tailCloseModel pbytes n start = tailCloseModel pbytes n (start + 2) := by
  unfold tailCloseModel
  have hstep : tailCloseModelAux pbytes n (n - start + 1) start =
      tailCloseModelAux pbytes n (n - start) (start + 2) := by
    simp [tailCloseModelAux, hlt, show pbytes start ≠ 0x22 by simp [hb], hb]
  rw [hstep]
  exact tailCloseModelAux_eq_of_bound pbytes n (n - start) (start + 2)
    (n - (start + 2) + 1) (by omega) (Nat.le_refl _)

private theorem tailCloseModel_skip_range (pbytes : Nat -> UInt8) (n start stop : Nat)
    (hle : start ≤ stop) (hend : stop ≤ n)
    (hsafe : ∀ j, start ≤ j -> j < stop -> pbytes j ≠ 0x22 ∧ pbytes j ≠ 0x5C) :
    tailCloseModel pbytes n start = tailCloseModel pbytes n stop := by
  have main : ∀ k, ∀ start, stop - start = k -> start ≤ stop ->
      (∀ j, start ≤ j -> j < stop -> pbytes j ≠ 0x22 ∧ pbytes j ≠ 0x5C) ->
      tailCloseModel pbytes n start = tailCloseModel pbytes n stop := by
    intro k
    refine Nat.strongRecOn k (fun k ih => ?_)
    intro start hk hs0 hsafe0
    by_cases heq : start = stop
    · subst heq; rfl
    · have hlt_stop : start < stop := by omega
      have hlt_n : start < n := by omega
      have hs := hsafe0 start (Nat.le_refl _) hlt_stop
      rw [tailCloseModel_other pbytes n start hlt_n hs.1 hs.2]
      have hk' : stop - (start + 1) < k := by omega
      exact ih (stop - (start + 1)) hk' (start + 1) (by omega) (by omega)
        (fun j hj1 hj2 => hsafe0 j (by omega) hj2)
  exact main (stop - start) start rfl hle hsafe

/-! ## Loop invariant and zero-block skipping -/

private theorem fcKeepFrom_lt (k : Nat) (hk : k ≤ 32) :
    fcKeepFrom k < 2 ^ 32 := by
  unfold fcKeepFrom
  have hpos := Nat.two_pow_pos k
  have hle : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  omega

private def fcInv (pbytes : Nat -> UInt8) (n base mask pos : Nat) : Prop :=
  base + 32 ≤ n ∧
  mask < 2 ^ 32 ∧
  mask ≠ 0 ∧
  base ≤ pos ∧
  pos < base + 32 ∧
  pos = base + ctzNatAux mask 32 ∧
  mask = fcBlockMask pbytes base &&& fcKeepFrom (pos - base)

private theorem fcInv_pos_lt_n {pbytes : Nat -> UInt8} {n base mask pos : Nat}
    (h : fcInv pbytes n base mask pos) : pos < n := by
  rcases h with ⟨hb, hm, hne, hle, hlt, _, _⟩
  omega

private theorem fcInv_mask_lt {pbytes : Nat -> UInt8} {n base mask pos : Nat}
    (h : fcInv pbytes n base mask pos) : mask < 2 ^ 32 := h.2.1

private theorem fcInv_mask_ne {pbytes : Nat -> UInt8} {n base mask pos : Nat}
    (h : fcInv pbytes n base mask pos) : mask ≠ 0 := h.2.2.1

private theorem fcInv_base_le {pbytes : Nat -> UInt8} {n base mask pos : Nat}
    (h : fcInv pbytes n base mask pos) : base ≤ pos := h.2.2.2.1

private theorem fcInv_pos_in {pbytes : Nat -> UInt8} {n base mask pos : Nat}
    (h : fcInv pbytes n base mask pos) : pos < base + 32 := h.2.2.2.2.1

private theorem fcInv_off_eq {pbytes : Nat -> UInt8} {n base mask pos : Nat}
    (h : fcInv pbytes n base mask pos) : pos - base = ctzNatAux mask 32 := by
  have := h.2.2.2.2.2.1
  have hbase := h.2.2.2.1
  omega

private theorem fcInv_ctz_bit {pbytes : Nat -> UInt8} {n base mask pos : Nat}
    (h : fcInv pbytes n base mask pos) :
    mask.testBit (ctzNatAux mask 32) = true ∧
    ∀ j, j < ctzNatAux mask 32 → mask.testBit j = false := by
  have hmlt := fcInv_mask_lt h
  have hne := fcInv_mask_ne h
  have hpos : 0 < mask := Nat.pos_of_ne_zero hne
  exact ctzNatAux_testBit_spec mask 32 hpos hmlt

private theorem fcInv_off_lt {pbytes : Nat -> UInt8} {n base mask pos : Nat}
    (h : fcInv pbytes n base mask pos) : ctzNatAux mask 32 < 32 := by
  have hmlt := fcInv_mask_lt h
  have hne := fcInv_mask_ne h
  have hpos : 0 < mask := Nat.pos_of_ne_zero hne
  exact ctzNatAux_lt_of_pos_width mask 32 hpos hmlt

private theorem fcInv_after_mask (pbytes : Nat -> UInt8) (n base k mask' : Nat)
    (hbase32 : base + 32 ≤ n) (hk : k ≤ 32)
    (hmask' : mask' = fcBlockMask pbytes base &&& fcKeepFrom k) (hne : mask' ≠ 0) :
    fcInv pbytes n base mask' (base + ctzNatAux mask' 32) := by
  have hblocklt : fcBlockMask pbytes base < 2 ^ 32 := specialMaskModel_lt _
  have hkeeplt := fcKeepFrom_lt k hk
  have hmasklt : mask' < 2 ^ 32 := by
    rw [hmask']
    simpa using Nat.and_lt_two_pow (fcBlockMask pbytes base)
      (y := fcKeepFrom k) (n := 32) hkeeplt
  have hmaskpos : 0 < mask' := Nat.pos_of_ne_zero hne
  have hc_lt : ctzNatAux mask' 32 < 32 :=
    ctzNatAux_lt_of_pos_width mask' 32 hmaskpos hmasklt
  have hred := fcCtz_mask_reduce (fcBlockMask pbytes base) k hk
    (by rw [← hmask']; exact hne)
  have hmaskc : mask' = fcBlockMask pbytes base &&& fcKeepFrom (ctzNatAux mask' 32) := by
    rw [hmask']
    exact hred
  refine ⟨hbase32, hmasklt, hne, by omega, by omega, by omega, ?_⟩
  rw [show base + ctzNatAux mask' 32 - base = ctzNatAux mask' 32 by omega]
  exact hmaskc

private theorem fcInv_of_block (pbytes : Nat -> UInt8) (n base mask pos : Nat)
    (hbase32 : base + 32 ≤ n)
    (hmask : mask = fcBlockMask pbytes base) (hne : mask ≠ 0)
    (hpos : pos = base + ctzNatAux mask 32) :
    fcInv pbytes n base mask pos := by
  have hblocklt : fcBlockMask pbytes base < 2 ^ 32 := specialMaskModel_lt _
  have hmasklt : mask < 2 ^ 32 := by rw [hmask]; exact hblocklt
  have hmaskpos : 0 < mask := Nat.pos_of_ne_zero hne
  have hc_lt : ctzNatAux mask 32 < 32 :=
    ctzNatAux_lt_of_pos_width mask 32 hmaskpos hmasklt
  have hcanon := fcCtz_mask_eq mask hmaskpos hmasklt
  have hrepr : mask = fcBlockMask pbytes base &&& fcKeepFrom (ctzNatAux mask 32) := by
    calc
      mask = mask &&& fcKeepFrom (ctzNatAux mask 32) := hcanon.symm
      _ = fcBlockMask pbytes base &&& fcKeepFrom (ctzNatAux mask 32) := by rw [hmask]
  refine ⟨hbase32, hmasklt, hne, by omega, by omega, hpos, ?_⟩
  have hsub : pos - base = ctzNatAux mask 32 := by omega
  rw [hsub]
  exact hrepr

private theorem fcState_push (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0
    base mask pos : Nat) (extra : Env) (id : LocalId) (v : Val) (m : Mutability) :
    { fcState pbytes n i0 base0 mask0 pos0 base mask pos extra with
        env := ⟨id, v, m⟩ :: (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra).env } =
      fcState pbytes n i0 base0 mask0 pos0 base mask pos (⟨id, v, m⟩ :: extra) := by
  simp [fcState, List.cons_append]

private def fcSkipBlocksAux (pbytes : Nat -> UInt8) (n : Nat) :
    Nat -> Nat -> Nat
  | 0, base => base
  | fuel + 1, base =>
      if h : base + 32 ≤ n ∧ fcBlockMask pbytes base = 0 then
        fcSkipBlocksAux pbytes n fuel (base + 32)
      else base

private def fcSkipBlocks (pbytes : Nat -> UInt8) (n base : Nat) : Nat :=
  fcSkipBlocksAux pbytes n (n + 1) base

private theorem fcSkipBlocksAux_props (pbytes : Nat -> UInt8) (n : Nat) :
    ∀ fuel, ∀ base, n - base + 1 ≤ fuel → base ≤ n →
      let b := fcSkipBlocksAux pbytes n fuel base
      base ≤ b ∧ b ≤ n ∧
      ((b + 32 ≤ n ∧ fcBlockMask pbytes b ≠ 0) ∨ b + 32 > n) ∧
      (∀ t, base + 32 * t < b → fcBlockMask pbytes (base + 32 * t) = 0) := by
  intro fuel
  induction fuel with
  | zero =>
      intro base hbound hbase
      omega
  | succ fuel ih =>
      intro base hbound hbase
      by_cases hcond : base + 32 ≤ n ∧ fcBlockMask pbytes base = 0
      · have hstep : fcSkipBlocksAux pbytes n (fuel + 1) base =
            fcSkipBlocksAux pbytes n fuel (base + 32) := by
          simp [fcSkipBlocksAux, hcond]
        rw [hstep]
        have hbound' : n - (base + 32) + 1 ≤ fuel := by omega
        have hprop := ih (base + 32) hbound' (by omega)
        obtain ⟨hge, hle, hcase, hzeros⟩ := hprop
        refine ⟨by omega, hle, hcase, ?_⟩
        intro t ht
        cases t with
        | zero =>
            simpa using hcond.2
        | succ t' =>
            have hcalc : base + 32 * (t' + 1) = (base + 32) + 32 * t' := by
              rw [Nat.mul_succ]
              omega
            rw [hcalc]
            apply hzeros t'
            rw [← hcalc]
            exact ht
      · have hstop : fcSkipBlocksAux pbytes n (fuel + 1) base = base := by
          simp [fcSkipBlocksAux, hcond]
        rw [hstop]
        have hcase : (base + 32 ≤ n ∧ fcBlockMask pbytes base ≠ 0) ∨ base + 32 > n := by
          by_cases hle : base + 32 ≤ n
          · have hbm : fcBlockMask pbytes base ≠ 0 := by
              intro hz
              exact hcond ⟨hle, hz⟩
            exact Or.inl ⟨hle, hbm⟩
          · exact Or.inr (by omega)
        refine ⟨Nat.le_refl _, by omega, hcase, ?_⟩
        intro t ht
        omega

private theorem fcSkipBlocks_props (pbytes : Nat -> UInt8) (n base : Nat)
    (hbase : base + 32 ≤ n) :
    let b := fcSkipBlocks pbytes n base
    base ≤ b ∧ b ≤ n ∧
    ((b + 32 ≤ n ∧ fcBlockMask pbytes b ≠ 0) ∨ b + 32 > n) ∧
    (∀ t, base + 32 * t < b → fcBlockMask pbytes (base + 32 * t) = 0) := by
  unfold fcSkipBlocks
  exact fcSkipBlocksAux_props pbytes n (n + 1) base (by omega) (by omega)

private theorem fcSkipBlocksAux_succ_eq (pbytes : Nat -> UInt8) (n : Nat) :
    ∀ (fuel base : Nat), n - base + 1 ≤ fuel →
      fcSkipBlocksAux pbytes n (fuel + 1) base = fcSkipBlocksAux pbytes n fuel base := by
  intro fuel
  induction fuel with
  | zero =>
      intro base hbound
      omega
  | succ fuel ih =>
      intro base hbound
      by_cases hcond : base + 32 ≤ n ∧ fcBlockMask pbytes base = 0
      · have h1 : fcSkipBlocksAux pbytes n (fuel + 2) base =
            fcSkipBlocksAux pbytes n (fuel + 1) (base + 32) := by
          simp [fcSkipBlocksAux, hcond]
        have h2 : fcSkipBlocksAux pbytes n (fuel + 1) base =
            fcSkipBlocksAux pbytes n fuel (base + 32) := by
          simp [fcSkipBlocksAux, hcond]
        rw [h1, h2]
        apply ih (base + 32)
        omega
      · simp [fcSkipBlocksAux, hcond]

private theorem fcSkipBlocks_step (pbytes : Nat -> UInt8) (n base : Nat)
    (hcond : base + 32 ≤ n ∧ fcBlockMask pbytes base = 0) :
    fcSkipBlocks pbytes n base = fcSkipBlocks pbytes n (base + 32) := by
  unfold fcSkipBlocks
  have h1 : fcSkipBlocksAux pbytes n (n + 1) base =
      fcSkipBlocksAux pbytes n n (base + 32) := by
    simp [fcSkipBlocksAux, hcond]
  have hbound : n - (base + 32) + 1 ≤ n := by omega
  have h2 := fcSkipBlocksAux_succ_eq pbytes n n (base + 32) hbound
  rw [h1]
  exact h2.symm

private theorem fcSkipBlocks_stop (pbytes : Nat -> UInt8) (n base : Nat)
    (hnot : ¬ (base + 32 ≤ n ∧ fcBlockMask pbytes base = 0)) :
    fcSkipBlocks pbytes n base = base := by
  unfold fcSkipBlocks
  simp [fcSkipBlocksAux, hnot]

/-! ## Inner zero-mask loop -/

private theorem run_fcInnerBody
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hfunc2 : p.func? 2 = some specialMaskId2Func)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hbase32 : base + 32 ≤ n)
    (fuel : Nat) (hfuel : 1000 + n ≤ fuel) :
    (base + 64 > n ∧
      (match tailCloseModel pbytes n (base + 32) with
       | some q => ∃ st', runTask p o fuel
           (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
             fcInnerWhileBody) =
           .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
           st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧
           st'.nextAlloc = 0
       | none => ∃ st', runTask p o fuel
           (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
             fcInnerWhileBody) =
           .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
           st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧
           st'.nextAlloc = 0))
    ∨ (base + 64 ≤ n ∧
      ∃ extra', runTask p o fuel
          (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
            fcInnerWhileBody) =
          .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 (base + 32)
            (fcBlockMask pbytes (base + 32)) pos extra')) ∧
        fcExtraOk extra') := by
  let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
  let b1 : Nat := base + 32
  have hbase64 : base < 2 ^ 64 := by omega
  have hbase_safe : base + 32 < 2 ^ 64 := by omega
  have hb1_64 : b1 < 2 ^ 64 := by dsimp [b1]; omega
  have hb1_safe : b1 + 32 < 2 ^ 64 := by dsimp [b1]; omega
  have h6 : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩ :=
    fcState_lookup6 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have h5 : Env.lookup st.env 5 = some ⟨5, nVal n, .const⟩ :=
    fcState_lookup5 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have hbaseAddEval : evalFCExpr p st baseAdd32Expr =
      some (.scalar (.int false 64 b1)) := by
    simpa [b1] using evalFC_baseAdd32 p h6 hbase64 hbase_safe
  have hbaseAddRun : runTask p o (fuel - 2) (.expr st baseAdd32Expr) =
      .ev (.ok (.scalar (.int false 64 b1)) st) :=
    fc_run_expr p o (fuel - 2) st baseAdd32Expr _ (by omega)
      (by fc_depth) hbaseAddEval
  have hassign1 : runTask p o (fuel - 1) (.stmt st assignBaseAdd32) =
      .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 b1 mask pos extra)) := by
    have hrhs : runTask p o (fuel - 1 - 1) (.expr st baseAdd32Expr) =
        .ev (.ok (.scalar (.int false 64 b1)) st) := by
      rwa [show fuel - 1 - 1 = fuel - 2 by omega]
    have henv := fcEnv_assign6 pbytes n i0 base0 mask0 pos0 base mask pos b1 extra hextra
    have h := sc_stmt_assign p o (fuel - 1) (by omega) st 6 baseAdd32Expr
      (.scalar (.int false 64 b1)) st
      (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 b1 mask pos)
      hrhs (by simpa [st, fcState, baseVal] using henv)
    simpa [st, fcState, b1, baseVal] using h
  let st1 : State := fcState pbytes n i0 base0 mask0 pos0 b1 mask pos extra
  have h6_1 : Env.lookup st1.env 6 = some ⟨6, baseVal b1, .var⟩ :=
    fcState_lookup6 pbytes n i0 base0 mask0 pos0 b1 mask pos extra hextra
  have h5_1 : Env.lookup st1.env 5 = some ⟨5, nVal n, .const⟩ :=
    fcState_lookup5 pbytes n i0 base0 mask0 pos0 b1 mask pos extra hextra
  have hguardEval : evalFCExpr p st1 guardBase =
      some (.scalar (.bool (decide (n < b1 + 32)))) :=
    evalFC_guardBase p h6_1 h5_1 hb1_64 hb1_safe
  have hguardRun : runTask p o (fuel - 3) (.expr st1 guardBase) =
      .ev (.ok (.scalar (.bool (decide (n < b1 + 32)))) st1) :=
    fc_run_expr p o (fuel - 3) st1 guardBase _ (by omega)
      (by fc_depth) hguardEval
  have hguard_dec : decide (n < b1 + 32) = decide (base + 64 > n) := by
    simp [b1, Nat.add_assoc]
  have hself1 : Env.lookup st1.env 0 = some ⟨0, fcSelfVal, .const⟩ :=
    fcState_lookup0 pbytes n i0 base0 mask0 pos0 b1 mask pos extra hextra
  have h4_1 : Env.lookup st1.env 4 = some ⟨4, docVal, .const⟩ :=
    fcState_lookup4 pbytes n i0 base0 mask0 pos0 b1 mask pos extra hextra
  have hheap1 : st1.heap = parserDocHeap pbytes n i0 := rfl
  have hnext1 : st1.nextAlloc = 0 := rfl
  have hdefers1 : st1.defers = [] := rfl
  by_cases hguard : base + 64 > n
  · have hdecTrue : decide (n < b1 + 32) = true := by
      rw [hguard_dec]
      exact decide_eq_true hguard
    have hcondTrue : runTask p o (fuel - 3) (.expr st1 guardBase) =
        .ev (.ok (.scalar (.bool true)) st1) := by
      simpa [hdecTrue] using hguardRun
    have htailExpr := run_tailCallExpr p o hlayout hfunc0 hfunc1 hglob
      (st := st1) (pbytes := pbytes) (n := n) (i0 := i0) (base := b1)
      hheap1 hnext1 hself1 h6_1 (by omega) hi0 hb1_64 (fuel - 4) (by omega)
    left
    refine ⟨hguard, ?_⟩
    cases hm : tailCloseModel pbytes n b1 with
    | some q =>
        have hexpr : runTask p o (fuel - 4) (.expr st1 tailCallExpr) =
            .ev (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { st1 with heap := parserDocHeap pbytes n i0 }) := by
          have hh := htailExpr
          rw [hm] at hh
          exact hh
        have hret : runTask p o (fuel - 3) (.stmt st1 retTailStmt) =
            .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { st1 with heap := parserDocHeap pbytes n i0 }) := by
          have hh := sc_stmt_ret p o (fuel - 3) (by omega) st1 tailCallExpr
            (.ok tailCloseRetTy (.scalar (.int false 64 q)))
            { st1 with heap := parserDocHeap pbytes n i0 }
            (by rwa [show fuel - 3 - 1 = fuel - 4 by omega])
          simpa [retTailStmt] using hh
        have hite : runTask p o (fuel - 2)
            (.stmt st1 (.ite s guardBase retTailStmt fcSkip)) =
            .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { st1 with heap := parserDocHeap pbytes n i0 }) := by
          have hh := sc_stmt_ite_true p o (fuel - 2) (by omega) st1 guardBase
            retTailStmt fcSkip
            (.ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { st1 with heap := parserDocHeap pbytes n i0 }))
            (by rwa [show fuel - 2 - 1 = fuel - 3 by omega])
            (by rwa [show fuel - 2 - 1 = fuel - 3 by omega])
          exact hh
        have hrest : runTask p o (fuel - 1)
            (.stmt st1 (.seq s (.ite s guardBase retTailStmt fcSkip)
              (.decl s .const 12 docTy ptrAddrExpr
                (.seq s (assignMaskCall 12) fcSkip)))) =
            .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { st1 with heap := parserDocHeap pbytes n i0 }) := by
          have hh := sc_stmt_seq_returned p o (fuel - 1) (by omega) st1
            (.ite s guardBase retTailStmt fcSkip)
            (.decl s .const 12 docTy ptrAddrExpr
              (.seq s (assignMaskCall 12) fcSkip))
            (.ok tailCloseRetTy (.scalar (.int false 64 q)))
            { st1 with heap := parserDocHeap pbytes n i0 }
            (by rwa [show fuel - 1 - 1 = fuel - 2 by omega])
          exact hh
        have hbody : runTask p o fuel
            (.stmt st fcInnerWhileBody) =
            .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { st1 with heap := parserDocHeap pbytes n i0 }) := by
          have hh := sc_stmt_seq p o fuel (by omega) st assignBaseAdd32
            (.seq s (.ite s guardBase retTailStmt fcSkip)
              (.decl s .const 12 docTy ptrAddrExpr
                (.seq s (assignMaskCall 12) fcSkip)))
            st1 _
            (by simpa [st1] using hassign1)
            (by simpa using hrest)
          simpa [fcInnerWhileBody] using hh
        refine ⟨{ st1 with heap := parserDocHeap pbytes n i0 }, ?_, rfl, hdefers1, hnext1⟩
        simpa [st] using hbody
    | none =>
        have hexpr : runTask p o (fuel - 4) (.expr st1 tailCallExpr) =
            .ev (.ok (.err tailCloseRetTy refusedCode)
              { st1 with heap := tailCloseFailHeap pbytes n i0 }) := by
          have hh := htailExpr
          rw [hm] at hh
          exact hh
        have hret : runTask p o (fuel - 3) (.stmt st1 retTailStmt) =
            .ex (.returned (.err tailCloseRetTy refusedCode)
              { st1 with heap := tailCloseFailHeap pbytes n i0 }) := by
          have hh := sc_stmt_ret p o (fuel - 3) (by omega) st1 tailCallExpr
            (.err tailCloseRetTy refusedCode)
            { st1 with heap := tailCloseFailHeap pbytes n i0 }
            (by rwa [show fuel - 3 - 1 = fuel - 4 by omega])
          simpa [retTailStmt] using hh
        have hite : runTask p o (fuel - 2)
            (.stmt st1 (.ite s guardBase retTailStmt fcSkip)) =
            .ex (.returned (.err tailCloseRetTy refusedCode)
              { st1 with heap := tailCloseFailHeap pbytes n i0 }) := by
          have hh := sc_stmt_ite_true p o (fuel - 2) (by omega) st1 guardBase
            retTailStmt fcSkip
            (.ex (.returned (.err tailCloseRetTy refusedCode)
              { st1 with heap := tailCloseFailHeap pbytes n i0 }))
            (by rwa [show fuel - 2 - 1 = fuel - 3 by omega])
            (by rwa [show fuel - 2 - 1 = fuel - 3 by omega])
          exact hh
        have hrest : runTask p o (fuel - 1)
            (.stmt st1 (.seq s (.ite s guardBase retTailStmt fcSkip)
              (.decl s .const 12 docTy ptrAddrExpr
                (.seq s (assignMaskCall 12) fcSkip)))) =
            .ex (.returned (.err tailCloseRetTy refusedCode)
              { st1 with heap := tailCloseFailHeap pbytes n i0 }) := by
          have hh := sc_stmt_seq_returned p o (fuel - 1) (by omega) st1
            (.ite s guardBase retTailStmt fcSkip)
            (.decl s .const 12 docTy ptrAddrExpr
              (.seq s (assignMaskCall 12) fcSkip))
            (.err tailCloseRetTy refusedCode)
            { st1 with heap := tailCloseFailHeap pbytes n i0 }
            (by rwa [show fuel - 1 - 1 = fuel - 2 by omega])
          exact hh
        have hbody : runTask p o fuel
            (.stmt st fcInnerWhileBody) =
            .ex (.returned (.err tailCloseRetTy refusedCode)
              { st1 with heap := tailCloseFailHeap pbytes n i0 }) := by
          have hh := sc_stmt_seq p o fuel (by omega) st assignBaseAdd32
            (.seq s (.ite s guardBase retTailStmt fcSkip)
              (.decl s .const 12 docTy ptrAddrExpr
                (.seq s (assignMaskCall 12) fcSkip)))
            st1 _
            (by simpa [st1] using hassign1)
            (by simpa using hrest)
          simpa [fcInnerWhileBody] using hh
        refine ⟨{ st1 with heap := tailCloseFailHeap pbytes n i0 }, ?_, rfl, hdefers1, hnext1⟩
        simpa [st] using hbody
  · have hle64 : base + 64 ≤ n := by omega
    have hdecFalse : decide (n < b1 + 32) = false := by
      rw [hguard_dec]
      exact decide_eq_false (by omega)
    have hcondFalse : runTask p o (fuel - 3) (.expr st1 guardBase) =
        .ev (.ok (.scalar (.bool false)) st1) := by
      simpa [hdecFalse] using hguardRun
    have hskipBranch : runTask p o (fuel - 3) (.stmt st1 fcSkip) =
        .ex (.normal st1) := by
      simpa [fcSkip] using sc_stmt_skip p o (fuel - 3) (by omega) st1
    have hiteFalse : runTask p o (fuel - 2)
        (.stmt st1 (.ite s guardBase retTailStmt fcSkip)) =
        .ex (.normal st1) := by
      have hh := sc_stmt_ite_false p o (fuel - 2) (by omega) st1 guardBase
        retTailStmt fcSkip (.ex (.normal st1))
        (by rwa [show fuel - 2 - 1 = fuel - 3 by omega])
        (by rwa [show fuel - 2 - 1 = fuel - 3 by omega])
      exact hh
    have hptrEval : evalFCExpr p st1 ptrAddrExpr =
        some (.manyPtr (fcPtrAt b1) Ty.u8) :=
      evalFC_ptrAddrExpr p h4_1 h6_1 hb1_64
    have hptrRun : runTask p o (fuel - 3) (.expr st1 ptrAddrExpr) =
        .ev (.ok (.manyPtr (fcPtrAt b1) Ty.u8) st1) :=
      fc_run_expr p o (fuel - 3) st1 ptrAddrExpr _ (by omega)
        (by fc_depth) hptrEval
    let vptr : Val := .manyPtr (fcPtrAt b1) Ty.u8
    let extraQ : Env := ⟨12, vptr, .const⟩ :: extra
    let stQ : State := fcState pbytes n i0 base0 mask0 pos0 b1 mask pos extraQ
    have hextraQ : fcExtraOk extraQ := fcExtraOk_cons hextra (by decide)
    have hstQpush : { st1 with env := ⟨12, vptr, .const⟩ :: st1.env } = stQ := by
      simpa [st1, extraQ, stQ] using
        fcState_push pbytes n i0 base0 mask0 pos0 b1 mask pos extra 12 vptr .const
    have hlocQ : Env.lookup stQ.env 12 =
        some ⟨12, .manyPtr (fcPtrAt b1) Ty.u8, .const⟩ := by
      simp [stQ, fcState, extraQ, vptr, Env.lookup]
    have hheapQ : stQ.heap = parserDocHeap pbytes n i0 := rfl
    have hb1_bound : b1 + 32 ≤ n := by dsimp [b1]; omega
    have hmaskRun : runTask p o (fuel - 5) (.expr stQ (maskCallExpr 12)) =
        .ev (.ok (.scalar (.int false 32 (fcBlockMask pbytes b1))) stQ) :=
      run_maskCallExpr p o hfunc2 hlocQ hheapQ hb1_bound (fuel - 5) (by omega)
    let stFinal : State := fcState pbytes n i0 base0 mask0 pos0 b1
      (fcBlockMask pbytes b1) pos extraQ
    have hmaskAssign : runTask p o (fuel - 4) (.stmt stQ (assignMaskCall 12)) =
        .ex (.normal stFinal) := by
      have hrhs : runTask p o (fuel - 4 - 1) (.expr stQ (maskCallExpr 12)) =
          .ev (.ok (.scalar (.int false 32 (fcBlockMask pbytes b1))) stQ) := by
        rw [show fuel - 4 - 1 = fuel - 5 by omega]
        exact hmaskRun
      have henv := fcEnv_assign7 pbytes n i0 base0 mask0 pos0 b1 mask pos
        (fcBlockMask pbytes b1) extraQ hextraQ
      have hh := sc_stmt_assign p o (fuel - 4) (by omega) stQ 7 (maskCallExpr 12)
        (.scalar (.int false 32 (fcBlockMask pbytes b1))) stQ
        (extraQ ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 b1
          (fcBlockMask pbytes b1) pos)
        hrhs (by simpa [stQ, fcState, extraQ, maskVal] using henv)
      simpa [assignMaskCall, stQ, extraQ, fcState, maskVal, stFinal] using hh
    have hskipFinal : runTask p o (fuel - 4) (.stmt stFinal fcSkip) =
        .ex (.normal stFinal) := by
      simpa [fcSkip] using sc_stmt_skip p o (fuel - 4) (by omega) stFinal
    have hbodySeq : runTask p o (fuel - 3)
        (.stmt stQ (.seq s (assignMaskCall 12) fcSkip)) =
        .ex (.normal stFinal) := by
      have ha : runTask p o (fuel - 3 - 1) (.stmt stQ (assignMaskCall 12)) =
          .ex (.normal stFinal) := by
        rw [show fuel - 3 - 1 = fuel - 4 by omega]
        exact hmaskAssign
      have hb : runTask p o (fuel - 3 - 1) (.stmt stFinal fcSkip) =
          .ex (.normal stFinal) := by
        rw [show fuel - 3 - 1 = fuel - 4 by omega]
        exact hskipFinal
      exact sc_stmt_seq p o (fuel - 3) (by omega) stQ
        (assignMaskCall 12) fcSkip stFinal (.ex (.normal stFinal)) ha hb
    have hdecl : runTask p o (fuel - 2)
        (.stmt st1 (.decl s .const 12 docTy ptrAddrExpr
          (.seq s (assignMaskCall 12) fcSkip))) =
        .ex (.normal stFinal) := by
      have hinit' : runTask p o (fuel - 2 - 1) (.expr st1 ptrAddrExpr) =
          .ev (.ok vptr st1) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        simpa [vptr] using hptrRun
      have hb' : runTask p o (fuel - 2 - 1)
          (.stmt { st1 with env := ⟨12, vptr, .const⟩ :: st1.env }
            (.seq s (assignMaskCall 12) fcSkip)) =
          .ex (.normal stFinal) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        simpa [hstQpush, stFinal] using hbodySeq
      exact sc_stmt_decl p o (fuel - 2) (by omega) st1 .const 12
        docTy ptrAddrExpr
        (.seq s (assignMaskCall 12) fcSkip) vptr st1
        (.ex (.normal stFinal)) hinit' hb'
    have hrestNorm : runTask p o (fuel - 1)
        (.stmt st1 (.seq s (.ite s guardBase retTailStmt fcSkip)
          (.decl s .const 12 docTy ptrAddrExpr
            (.seq s (assignMaskCall 12) fcSkip)))) =
        .ex (.normal stFinal) := by
      have ha : runTask p o (fuel - 1 - 1)
          (.stmt st1 (.ite s guardBase retTailStmt fcSkip)) =
          .ex (.normal st1) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        exact hiteFalse
      have hb : runTask p o (fuel - 1 - 1)
          (.stmt st1 (.decl s .const 12 docTy ptrAddrExpr
            (.seq s (assignMaskCall 12) fcSkip))) =
          .ex (.normal stFinal) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        exact hdecl
      exact sc_stmt_seq p o (fuel - 1) (by omega) st1
        (.ite s guardBase retTailStmt fcSkip)
        (.decl s .const 12 docTy ptrAddrExpr
          (.seq s (assignMaskCall 12) fcSkip))
        st1 (.ex (.normal stFinal)) ha hb
    have hbodyNorm : runTask p o fuel
        (.stmt st fcInnerWhileBody) =
        .ex (.normal stFinal) := by
      have hh := sc_stmt_seq p o fuel (by omega) st assignBaseAdd32
        (.seq s (.ite s guardBase retTailStmt fcSkip)
          (.decl s .const 12 docTy ptrAddrExpr
            (.seq s (assignMaskCall 12) fcSkip)))
        st1 _
        (by simpa [st1] using hassign1)
        (by simpa using hrestNorm)
      simpa [fcInnerWhileBody] using hh
    right
    refine ⟨by omega, extraQ, ?_, hextraQ⟩
    simpa [b1, stFinal] using hbodyNorm

private theorem run_fcInnerWhile
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hfunc2 : p.func? 2 = some specialMaskId2Func)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hbase32 : base + 32 ≤ n)
    (hmask : mask = fcBlockMask pbytes base)
    (fuel : Nat) (hfuel : 2000 + n + (n - base) ≤ fuel) :
    ((fcSkipBlocks pbytes n base + 32 ≤ n) ∧
      fcBlockMask pbytes (fcSkipBlocks pbytes n base) ≠ 0 ∧
      ∃ extra',
        runTask p o fuel
          (.loop (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
            condMaskZero none fcInnerWhileBody) =
          .ex (.normal (fcState pbytes n i0 base0 mask0 pos0
            (fcSkipBlocks pbytes n base)
            (fcBlockMask pbytes (fcSkipBlocks pbytes n base)) pos extra')) ∧
        fcExtraOk extra')
    ∨ ((fcSkipBlocks pbytes n base + 32 > n) ∧
      match tailCloseModel pbytes n (fcSkipBlocks pbytes n base) with
      | some q => ∃ st', runTask p o fuel
          (.loop (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
            condMaskZero none fcInnerWhileBody) =
          .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
          st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧
          st'.nextAlloc = 0
      | none => ∃ st', runTask p o fuel
          (.loop (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
            condMaskZero none fcInnerWhileBody) =
          .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
          st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧
          st'.nextAlloc = 0) := by
  have aux : ∀ k, ∀ (base mask pos : Nat) (extra : Env) (fuel : Nat),
      n - base = k → base + 32 ≤ n → mask = fcBlockMask pbytes base →
      fcExtraOk extra → 2000 + n + (n - base) ≤ fuel →
      ((fcSkipBlocks pbytes n base + 32 ≤ n) ∧
        fcBlockMask pbytes (fcSkipBlocks pbytes n base) ≠ 0 ∧
        ∃ extra',
          runTask p o fuel
            (.loop (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
              condMaskZero none fcInnerWhileBody) =
            .ex (.normal (fcState pbytes n i0 base0 mask0 pos0
              (fcSkipBlocks pbytes n base)
              (fcBlockMask pbytes (fcSkipBlocks pbytes n base)) pos extra')) ∧
          fcExtraOk extra')
      ∨ ((fcSkipBlocks pbytes n base + 32 > n) ∧
        match tailCloseModel pbytes n (fcSkipBlocks pbytes n base) with
        | some q => ∃ st', runTask p o fuel
            (.loop (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
              condMaskZero none fcInnerWhileBody) =
            .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
            st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧
            st'.nextAlloc = 0
        | none => ∃ st', runTask p o fuel
            (.loop (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
              condMaskZero none fcInnerWhileBody) =
            .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
            st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧
            st'.nextAlloc = 0) := by
    intro k
    refine Nat.strongRecOn k (fun k ih => ?_)
    intro base mask pos extra fuel hk hbase32 hmask hextra hfuel
    let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
    have h7 : Env.lookup st.env 7 = some ⟨7, maskVal mask, .var⟩ :=
      fcState_lookup7 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
    have hcondEval := evalFC_condMaskZero p h7
    have hcondRun : runTask p o (fuel - 1) (.expr st condMaskZero) =
        .ev (.ok (.scalar (.bool (decide (mask = 0)))) st) :=
      fc_run_expr p o (fuel - 1) st condMaskZero _ (by omega)
        (by fc_depth) hcondEval
    by_cases hzero : fcBlockMask pbytes base = 0
    · have hstep : fcSkipBlocks pbytes n base = fcSkipBlocks pbytes n (base + 32) :=
        fcSkipBlocks_step pbytes n base ⟨hbase32, hzero⟩
      have hmask0 : mask = 0 := by rw [hmask, hzero]
      have hdecTrue : decide (mask = 0) = true := decide_eq_true hmask0
      have hcondTrue : runTask p o (fuel - 1) (.expr st condMaskZero) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [hdecTrue] using hcondRun
      have hbody := run_fcInnerBody p o hlayout hfunc0 hfunc1 hfunc2 hglob
        pbytes n i0 base0 mask0 pos0 base mask pos extra hextra hn hi0 hbase32
        (fuel - 1) (by omega)
      by_cases hguard : base + 64 > n
      · have htail : (base + 32) + 32 > n := by omega
        have hbstop : fcSkipBlocks pbytes n (base + 32) = base + 32 := by
          apply fcSkipBlocks_stop
          intro hc
          omega
        have hbeq : fcSkipBlocks pbytes n base = base + 32 := by
          rw [hstep, hbstop]
        rw [hbeq]
        -- Show the guard-true body disjunction gives the tail result.
        have hbodyL : base + 64 > n ∧
            (match tailCloseModel pbytes n (base + 32) with
             | some q => ∃ st', runTask p o (fuel - 1)
                 (.stmt st fcInnerWhileBody) =
                 .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
                 st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0
             | none => ∃ st', runTask p o (fuel - 1)
                 (.stmt st fcInnerWhileBody) =
                 .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
                 st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧
                 st'.nextAlloc = 0) := by
          rcases hbody with hL | hR
          · exact hL
          · omega
        refine Or.inr ⟨by omega, ?_⟩
        cases hm : tailCloseModel pbytes n (base + 32) with
        | some q =>
            rw [hm] at hbodyL
            obtain ⟨_, st', hbodyRet, hheap, hdef, hnext⟩ := hbodyL
            refine ⟨st', ?_, hheap, hdef, hnext⟩
            exact sc_loop_returned p o fuel (by omega) st st' condMaskZero
              fcInnerWhileBody _ hcondTrue hbodyRet
        | none =>
            rw [hm] at hbodyL
            obtain ⟨_, st', hbodyRet, hheap, hdef, hnext⟩ := hbodyL
            refine ⟨st', ?_, hheap, hdef, hnext⟩
            exact sc_loop_returned p o fuel (by omega) st st' condMaskZero
              fcInnerWhileBody _ hcondTrue hbodyRet
      · have hle64 : base + 64 ≤ n := by omega
        have hbodyR : base + 64 ≤ n ∧
            ∃ extra', runTask p o (fuel - 1) (.stmt st fcInnerWhileBody) =
              .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 (base + 32)
                (fcBlockMask pbytes (base + 32)) pos extra')) ∧
              fcExtraOk extra' := by
          rcases hbody with hL | hR
          · omega
          · exact hR
        obtain ⟨_, extra1, hbodyNorm, hextra1⟩ := hbodyR
        let b1 : Nat := base + 32
        let st1 : State := fcState pbytes n i0 base0 mask0 pos0 b1
          (fcBlockMask pbytes b1) pos extra1
        have hbodyNorm' : runTask p o (fuel - 1) (.stmt st fcInnerWhileBody) =
            .ex (.normal st1) := by
          simpa [b1, st1] using hbodyNorm
        have hloopEq := sc_loop_normal p o fuel (by omega) st st1 condMaskZero
          fcInnerWhileBody hcondTrue (by simpa [st] using hbodyNorm')
        have hk' : n - b1 < k := by omega
        have hb1_32 : b1 + 32 ≤ n := by omega
        have hfuel' : 2000 + n + (n - b1) ≤ fuel - 1 := by omega
        have hrec := ih (n - b1) hk' b1 (fcBlockMask pbytes b1) pos extra1
          (fuel - 1) rfl hb1_32 rfl hextra1 hfuel'
        rw [hstep, hloopEq]
        simpa [b1, st1] using hrec
    · have hmaskne : mask ≠ 0 := by
        intro hm0
        apply hzero
        rw [← hmask, hm0]
      have hdecFalse : decide (mask = 0) = false := decide_eq_false hmaskne
      have hcondFalse : runTask p o (fuel - 1) (.expr st condMaskZero) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [hdecFalse] using hcondRun
      have hnot : ¬ (base + 32 ≤ n ∧ fcBlockMask pbytes base = 0) := by
        intro hc
        exact hzero hc.2
      have hbstop : fcSkipBlocks pbytes n base = base :=
        fcSkipBlocks_stop pbytes n base hnot
      rw [hbstop]
      left
      refine ⟨hbase32, hzero, extra, ?_, hextra⟩
      have hloop := sc_loop_false p o fuel (by omega) st condMaskZero
        fcInnerWhileBody hcondFalse
      simpa [st, hmask] using hloop
  exact aux (n - base) base mask pos extra fuel rfl hbase32 hmask hextra hfuel

private theorem run_fcIteGeNext
    (p : Program) (o : ExternOracle)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos next : Nat)
    (extraN : Env) (hextraN : fcExtraOk extraN)
    (hn : n + 34 < 2 ^ 64)
    (hbase64 : base < 2 ^ 64) (hbase_safe : base + 32 < 2 ^ 64)
    (hnext64 : next < 2 ^ 64) (hbase_le_next : base ≤ next)
    (h10 : Env.lookup extraN 10 = some ⟨10, .scalar (.bool false), .var⟩)
    (h11 : Env.lookup extraN 11 = some ⟨11, .scalar (.int false 64 next), .const⟩)
    (hmask32 : mask < 2 ^ 32)
    (fuel : Nat) (hfuel : 1000 + n ≤ fuel) :
    ((base + 32 ≤ next) ∧
      ∃ extra',
        Env.lookup extra' 10 = some ⟨10, .scalar (.bool true), .var⟩ ∧
        fcExtraOk extra' ∧
        runTask p o fuel
          (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extraN)
            fcIteGeNext) =
          .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extra')))
    ∨ ((next < base + 32) ∧
      let clear := next - base
      runTask p o fuel
        (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extraN)
          fcIteGeNext) =
        .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 base
          (mask &&& fcKeepFrom clear) pos
          (⟨12, .scalar (.int false 5 clear), .const⟩ :: extraN)))
      ∧ fcExtraOk (⟨12, .scalar (.int false 5 clear), .const⟩ :: extraN)) := by
  let stN : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extraN
  have h6N : Env.lookup stN.env 6 = some ⟨6, baseVal base, .var⟩ :=
    fcState_lookup6 pbytes n i0 base0 mask0 pos0 base mask pos extraN hextraN
  have h11st : Env.lookup stN.env 11 =
      some ⟨11, .scalar (.int false 64 next), .const⟩ := by
    dsimp only [stN, fcState]
    simp [lookup_append, h11]
  have h3cond : evalFCExpr p stN condNextGe =
      some (.scalar (.bool (decide (base + 32 ≤ next)))) :=
    evalFC_condNextGe p h6N h11st hbase64 hbase_safe
  have hcondRun : runTask p o (fuel - 1) (.expr stN condNextGe) =
      .ev (.ok (.scalar (.bool (decide (base + 32 ≤ next)))) stN) :=
    fc_run_expr p o (fuel - 1) stN condNextGe _ (by omega)
      (by fc_depth) h3cond
  by_cases hge : base + 32 ≤ next
  · have hdecTrue : decide (base + 32 ≤ next) = true := decide_eq_true hge
    have hcondTrue : runTask p o (fuel - 1) (.expr stN condNextGe) =
        .ev (.ok (.scalar (.bool true)) stN) := by
      simpa [hdecTrue] using hcondRun
    have hnextEval : evalFCExpr p stN nextLocE =
        some (.scalar (.int false 64 next)) := evalFC_nextLoc p h11st
    have hnextRun : runTask p o (fuel - 3) (.expr stN nextLocE) =
        .ev (.ok (.scalar (.int false 64 next)) stN) :=
      fc_run_expr p o (fuel - 3) stN nextLocE _ (by omega)
        (by fc_depth) hnextEval
    let stB : State := fcState pbytes n i0 base0 mask0 pos0 next mask pos extraN
    have hassignBase : runTask p o (fuel - 2) (.stmt stN assignBaseNext) =
        .ex (.normal stB) := by
      have hrhs : runTask p o (fuel - 2 - 1) (.expr stN nextLocE) =
          .ev (.ok (.scalar (.int false 64 next)) stN) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        exact hnextRun
      have henv := fcEnv_assign6 pbytes n i0 base0 mask0 pos0 base mask pos next extraN hextraN
      have hh := sc_stmt_assign p o (fuel - 2) (by omega) stN 6 nextLocE
        (.scalar (.int false 64 next)) stN
        (extraN ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 next mask pos)
        hrhs (by simpa [stN, fcState, baseVal] using henv)
      simpa [assignBaseNext, stN, stB, fcState, baseVal] using hh
    have hboolEval : evalFCExpr p stB (.boolLit s true) =
        some (.scalar (.bool true)) := evalFC_boolLit p stB true
    have hboolRun : runTask p o (fuel - 4) (.expr stB (.boolLit s true)) =
        .ev (.ok (.scalar (.bool true)) stB) :=
      fc_run_expr p o (fuel - 4) stB (.boolLit s true) _ (by omega)
        (by simp [fcExprDepth]) hboolEval
    obtain ⟨extraAdv, hassignExtra, hlookAdv, hokAdv⟩ :=
      fcEnv_assign_extra extraN 10 (.scalar (.bool true))
        ⟨10, .scalar (.bool false), .var⟩ h10 rfl hextraN
    have hassignAdv : runTask p o (fuel - 3) (.stmt stB assignAdvTrue) =
        .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)) := by
      have hrhs : runTask p o (fuel - 3 - 1) (.expr stB (.boolLit s true)) =
          .ev (.ok (.scalar (.bool true)) stB) := by
        rw [show fuel - 3 - 1 = fuel - 4 by omega]
        exact hboolRun
      have henv : Env.assign? stB.env 10 (.scalar (.bool true)) =
          .ok (extraAdv ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 next mask pos) := by
        have happ := env_assign_append_some extraN
          (fcBaseEnv pbytes n i0 base0 mask0 pos0 next mask pos) 10
          (.scalar (.bool true)) ⟨10, .scalar (.bool false), .var⟩ h10
        rw [hassignExtra] at happ
        simpa [stB, fcState] using happ
      have hh := sc_stmt_assign p o (fuel - 3) (by omega) stB 10
        (.boolLit s true) (.scalar (.bool true)) stB
        (extraAdv ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 next mask pos)
        hrhs henv
      simpa [assignAdvTrue, stB, fcState] using hh
    have hskipAdv : runTask p o (fuel - 3)
        (.stmt (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv) fcSkip) =
        .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)) := by
      simpa [fcSkip] using sc_stmt_skip p o (fuel - 3) (by omega)
        (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)
    have hseqAdv : runTask p o (fuel - 2)
        (.stmt stB (.seq s assignAdvTrue fcSkip)) =
        .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)) := by
      have ha : runTask p o (fuel - 2 - 1) (.stmt stB assignAdvTrue) =
          .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        exact hassignAdv
      have hb : runTask p o (fuel - 2 - 1)
          (.stmt (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv) fcSkip) =
          .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        exact hskipAdv
      exact sc_stmt_seq p o (fuel - 2) (by omega) stB assignAdvTrue fcSkip
        (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)
        (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)))
        ha hb
    have hbranch : runTask p o (fuel - 1)
        (.stmt stN (.seq s assignBaseNext (.seq s assignAdvTrue fcSkip))) =
        .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)) := by
      have ha : runTask p o (fuel - 1 - 1) (.stmt stN assignBaseNext) =
          .ex (.normal stB) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        exact hassignBase
      have hb : runTask p o (fuel - 1 - 1)
          (.stmt stB (.seq s assignAdvTrue fcSkip)) =
          .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        exact hseqAdv
      exact sc_stmt_seq p o (fuel - 1) (by omega) stN assignBaseNext
        (.seq s assignAdvTrue fcSkip) stB
        (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)))
        ha hb
    have hite : runTask p o fuel (.stmt stN fcIteGeNext) =
        .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)) := by
      have hh := sc_stmt_ite_true p o fuel (by omega) stN condNextGe
        (.seq s assignBaseNext (.seq s assignAdvTrue fcSkip))
        (.decl s .const 12 (Ty.int false 5) clearExpr
          (.seq s assignMaskClear fcSkip))
        (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv)))
        hcondTrue
        hbranch
      simpa [fcIteGeNext] using hh
    left
    refine ⟨hge, extraAdv, hlookAdv, hokAdv, ?_⟩
    simpa [stN] using hite
  · have hlt : next < base + 32 := by omega
    have hdecFalse : decide (base + 32 ≤ next) = false := decide_eq_false hge
    have hcondFalse : runTask p o (fuel - 1) (.expr stN condNextGe) =
        .ev (.ok (.scalar (.bool false)) stN) := by
      simpa [hdecFalse] using hcondRun
    let clear := next - base
    have hclear_lt : clear < 32 := by dsimp [clear]; omega
    have hclearEval : evalFCExpr p stN clearExpr =
        some (.scalar (.int false 5 clear)) :=
      evalFC_clearExpr p h6N h11st hnext64 hbase_le_next (by omega)
    have hclearRun : runTask p o (fuel - 2) (.expr stN clearExpr) =
        .ev (.ok (.scalar (.int false 5 clear)) stN) :=
      fc_run_expr p o (fuel - 2) stN clearExpr _ (by omega)
        (by fc_depth) hclearEval
    let extraC : Env := ⟨12, .scalar (.int false 5 clear), .const⟩ :: extraN
    have hextraC : fcExtraOk extraC := fcExtraOk_cons hextraN (by decide)
    let stC : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extraC
    have hstCpush : { stN with env := ⟨12, .scalar (.int false 5 clear), .const⟩ :: stN.env } = stC := by
      simpa [stN, extraC, stC] using
        fcState_push pbytes n i0 base0 mask0 pos0 base mask pos extraN 12
          (.scalar (.int false 5 clear)) .const
    have h7C : Env.lookup stC.env 7 = some ⟨7, maskVal mask, .var⟩ :=
      fcState_lookup7 pbytes n i0 base0 mask0 pos0 base mask pos extraC hextraC
    have h12C : Env.lookup stC.env 12 =
        some ⟨12, .scalar (.int false 5 clear), .const⟩ := by
      simp [stC, fcState, extraC, Env.lookup]
    have hmaskClearedVal : evalFCExpr p stC maskClearExpr =
        some (.scalar (.int false 32 (mask &&& fcKeepFrom clear))) :=
      evalFC_maskClearExpr p h7C h12C hmask32 hclear_lt
    have hmaskClearedRun : runTask p o (fuel - 4) (.expr stC maskClearExpr) =
        .ev (.ok (.scalar (.int false 32 (mask &&& fcKeepFrom clear))) stC) :=
      fc_run_expr p o (fuel - 4) stC maskClearExpr _ (by omega)
        (by fc_depth) hmaskClearedVal
    let stNew : State := fcState pbytes n i0 base0 mask0 pos0 base
      (mask &&& fcKeepFrom clear) pos extraC
    have hassignMask : runTask p o (fuel - 3) (.stmt stC assignMaskClear) =
        .ex (.normal stNew) := by
      have hrhs : runTask p o (fuel - 3 - 1) (.expr stC maskClearExpr) =
          .ev (.ok (.scalar (.int false 32 (mask &&& fcKeepFrom clear))) stC) := by
        rw [show fuel - 3 - 1 = fuel - 4 by omega]
        exact hmaskClearedRun
      have henv := fcEnv_assign7 pbytes n i0 base0 mask0 pos0 base mask pos
        (mask &&& fcKeepFrom clear) extraC hextraC
      have hh := sc_stmt_assign p o (fuel - 3) (by omega) stC 7 maskClearExpr
        (.scalar (.int false 32 (mask &&& fcKeepFrom clear))) stC
        (extraC ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base
          (mask &&& fcKeepFrom clear) pos)
        hrhs (by simpa [stC, fcState, extraC, maskVal] using henv)
      simpa [assignMaskClear, stC, extraC, fcState, maskVal, stNew] using hh
    have hskipNew : runTask p o (fuel - 3) (.stmt stNew fcSkip) =
        .ex (.normal stNew) := by
      simpa [fcSkip] using sc_stmt_skip p o (fuel - 3) (by omega) stNew
    have hseqMask : runTask p o (fuel - 2)
        (.stmt stC (.seq s assignMaskClear fcSkip)) =
        .ex (.normal stNew) := by
      have ha : runTask p o (fuel - 2 - 1) (.stmt stC assignMaskClear) =
          .ex (.normal stNew) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        exact hassignMask
      have hb : runTask p o (fuel - 2 - 1) (.stmt stNew fcSkip) =
          .ex (.normal stNew) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        exact hskipNew
      exact sc_stmt_seq p o (fuel - 2) (by omega) stC assignMaskClear fcSkip
        stNew (.ex (.normal stNew)) ha hb
    have hdecl : runTask p o (fuel - 1)
        (.stmt stN (.decl s .const 12 (Ty.int false 5) clearExpr
          (.seq s assignMaskClear fcSkip))) =
        .ex (.normal stNew) := by
      have hinit : runTask p o (fuel - 1 - 1) (.expr stN clearExpr) =
          .ev (.ok (.scalar (.int false 5 clear)) stN) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        exact hclearRun
      have hbody : runTask p o (fuel - 1 - 1)
          (.stmt { stN with env := ⟨12, .scalar (.int false 5 clear), .const⟩ :: stN.env }
            (.seq s assignMaskClear fcSkip)) =
          .ex (.normal stNew) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        simpa [hstCpush, stC, stNew] using hseqMask
      exact sc_stmt_decl p o (fuel - 1) (by omega) stN .const 12
        (Ty.int false 5) clearExpr (.seq s assignMaskClear fcSkip)
        (.scalar (.int false 5 clear)) stN (.ex (.normal stNew)) hinit hbody
    have hite : runTask p o fuel (.stmt stN fcIteGeNext) =
        .ex (.normal stNew) := by
      have hh := sc_stmt_ite_false p o fuel (by omega) stN condNextGe
        (.seq s assignBaseNext (.seq s assignAdvTrue fcSkip))
        (.decl s .const 12 (Ty.int false 5) clearExpr
          (.seq s assignMaskClear fcSkip))
        (.ex (.normal stNew))
        hcondFalse
        hdecl
      simpa [fcIteGeNext] using hh
    right
    refine ⟨hlt, ?_⟩
    dsimp only [clear]
    refine ⟨?_, hextraC⟩
    simpa [stN, stNew, extraC, clear] using hite

private theorem run_fcBackslashBranch
    (p : Program) (o : ExternOracle)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos c : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (h9 : Env.lookup extra 9 = some ⟨9, .scalar (.int false 8 c), .const⟩)
    (h10 : Env.lookup extra 10 = some ⟨10, .scalar (.bool false), .var⟩)
    (hn : n + 34 < 2 ^ 64) (hinv : fcInv pbytes n base mask pos)
    (fuel : Nat) (hfuel : 1200 + n ≤ fuel) :
    (c ≠ 92 ∧
      runTask p o fuel
        (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
          fcIteBackslash) =
        .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 base
          (mask &&& (mask - 1)) pos extra)))
    ∨ (c = 92 ∧ base + 32 ≤ pos + 2 ∧
      ∃ extra',
        Env.lookup extra' 10 = some ⟨10, .scalar (.bool true), .var⟩ ∧
        fcExtraOk extra' ∧
        runTask p o fuel
          (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
            fcIteBackslash) =
          .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 (pos + 2)
            mask pos extra')))
    ∨ (c = 92 ∧ pos + 2 < base + 32 ∧
      let clear := pos + 2 - base
      fcExtraOk (⟨12, .scalar (.int false 5 clear), .const⟩ ::
        ⟨11, .scalar (.int false 64 (pos + 2)), .const⟩ :: extra) ∧
      runTask p o fuel
        (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
          fcIteBackslash) =
        .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 base
          (mask &&& fcKeepFrom clear) pos
          (⟨12, .scalar (.int false 5 clear), .const⟩ ::
            ⟨11, .scalar (.int false 64 (pos + 2)), .const⟩ :: extra)))) := by
  let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
  have h9st : Env.lookup st.env 9 = some ⟨9, .scalar (.int false 8 c), .const⟩ := by
    simp [st, fcState, lookup_append, h9]
  have h7st : Env.lookup st.env 7 = some ⟨7, maskVal mask, .var⟩ :=
    fcState_lookup7 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have h8st : Env.lookup st.env 8 = some ⟨8, posVal pos, .var⟩ :=
    fcState_lookup8 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have hcondEval : evalFCExpr p st condBack =
      some (.scalar (.bool (decide (c = 92)))) := evalFC_condBack p h9st
  have hcondRun : runTask p o (fuel - 1) (.expr st condBack) =
      .ev (.ok (.scalar (.bool (decide (c = 92)))) st) :=
    fc_run_expr p o (fuel - 1) st condBack _ (by omega) (by fc_depth) hcondEval
  have hmask32 := fcInv_mask_lt hinv
  have hmaskne := fcInv_mask_ne hinv
  have hpos64 : pos < 2 ^ 64 := by
    have hb := hinv.1; have hlt := fcInv_pos_in hinv; omega
  have hsafe : pos + 2 < 2 ^ 64 := by
    have hb := hinv.1; have hlt := fcInv_pos_in hinv; omega
  have hbase64 : base < 2 ^ 64 := by have h := hinv.1; omega
  have hbase_safe : base + 32 < 2 ^ 64 := by have h := hinv.1; omega
  have hle_next : base ≤ pos + 2 := by have h := fcInv_base_le hinv; omega
  by_cases hc : c = 92
  · have hdecTrue : decide (c = 92) = true := decide_eq_true hc
    have hcondTrue : runTask p o (fuel - 1) (.expr st condBack) =
        .ev (.ok (.scalar (.bool true)) st) := by
      simpa [hdecTrue] using hcondRun
    have hnextEval : evalFCExpr p st nextExpr =
        some (.scalar (.int false 64 (pos + 2))) :=
      evalFC_nextExpr p h8st hpos64 hsafe
    have hnextRun : runTask p o (fuel - 2) (.expr st nextExpr) =
        .ev (.ok (.scalar (.int false 64 (pos + 2))) st) :=
      fc_run_expr p o (fuel - 2) st nextExpr _ (by omega)
        (by fc_depth) hnextEval
    let next := pos + 2
    let extraN : Env := ⟨11, .scalar (.int false 64 next), .const⟩ :: extra
    have hextraN : fcExtraOk extraN := fcExtraOk_cons hextra (by decide)
    let stN : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extraN
    have hstNpush : { st with env := ⟨11, .scalar (.int false 64 next), .const⟩ :: st.env } = stN := by
      simpa [st, extraN, stN] using
        fcState_push pbytes n i0 base0 mask0 pos0 base mask pos extra 11
          (.scalar (.int false 64 next)) .const
    have h10N : Env.lookup extraN 10 = some ⟨10, .scalar (.bool false), .var⟩ := by
      simp [extraN, Env.lookup, h10]
    have h11N : Env.lookup extraN 11 =
        some ⟨11, .scalar (.int false 64 next), .const⟩ := by
      simp [extraN, Env.lookup]
    have hge := run_fcIteGeNext p o pbytes n i0 base0 mask0 pos0 base mask pos next
      extraN hextraN hn hbase64 hbase_safe (by dsimp [next]; omega) hle_next
      h10N h11N hmask32 (fuel - 3) (by omega)
    rcases hge with hgeL | hgeR
    · obtain ⟨hgeCond, extraAdv, hlookAdv, hokAdv, hiteRun⟩ := hgeL
      let stAdv : State := fcState pbytes n i0 base0 mask0 pos0 next mask pos extraAdv
      have hskipAdv : runTask p o (fuel - 3) (.stmt stAdv fcSkip) =
          .ex (.normal stAdv) := by
        simpa [fcSkip] using sc_stmt_skip p o (fuel - 3) (by omega) stAdv
      have hseqTail : runTask p o (fuel - 2)
          (.stmt stN (.seq s fcIteGeNext fcSkip)) = .ex (.normal stAdv) := by
        have ha : runTask p o (fuel - 2 - 1) (.stmt stN fcIteGeNext) =
            .ex (.normal stAdv) := by
          rw [show fuel - 2 - 1 = fuel - 3 by omega]
          exact hiteRun
        have hb : runTask p o (fuel - 2 - 1) (.stmt stAdv fcSkip) =
            .ex (.normal stAdv) := by
          rw [show fuel - 2 - 1 = fuel - 3 by omega]
          exact hskipAdv
        exact sc_stmt_seq p o (fuel - 2) (by omega) stN fcIteGeNext fcSkip
          stAdv (.ex (.normal stAdv)) ha hb
      have hdecl : runTask p o (fuel - 1)
          (.stmt st (.decl s .const 11 Ty.u64 nextExpr
            (.seq s fcIteGeNext fcSkip))) = .ex (.normal stAdv) := by
        have hinit : runTask p o (fuel - 1 - 1) (.expr st nextExpr) =
            .ev (.ok (.scalar (.int false 64 (pos + 2))) st) := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]
          exact hnextRun
        have hbody : runTask p o (fuel - 1 - 1)
            (.stmt { st with env := ⟨11, .scalar (.int false 64 next), .const⟩ :: st.env }
              (.seq s fcIteGeNext fcSkip)) = .ex (.normal stAdv) := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]
          simpa [hstNpush, stN, stAdv] using hseqTail
        exact sc_stmt_decl p o (fuel - 1) (by omega) st .const 11 Ty.u64 nextExpr
          (.seq s fcIteGeNext fcSkip) (.scalar (.int false 64 next)) st
          (.ex (.normal stAdv)) hinit hbody
      have hite : runTask p o fuel (.stmt st fcIteBackslash) =
          .ex (.normal stAdv) := by
        have hh := sc_stmt_ite_true p o fuel (by omega) st condBack fcDeclNext
          (.seq s assignMaskMinus fcSkip) (.ex (.normal stAdv))
          hcondTrue hdecl
        simpa [fcIteBackslash, fcDeclNext] using hh
      right
      left
      refine ⟨hc, hgeCond, extraAdv, hlookAdv, hokAdv, ?_⟩
      simpa [st, stAdv, next] using hite
    · obtain ⟨hgeCondLT, hrest⟩ := hgeR
      obtain ⟨hiteRun, hokC⟩ := hrest
      let clear := next - base
      let extraC : Env := ⟨12, .scalar (.int false 5 clear), .const⟩ :: extraN
      let stNew : State := fcState pbytes n i0 base0 mask0 pos0 base
        (mask &&& fcKeepFrom clear) pos extraC
      have hskipNew : runTask p o (fuel - 3) (.stmt stNew fcSkip) =
          .ex (.normal stNew) := by
        simpa [fcSkip] using sc_stmt_skip p o (fuel - 3) (by omega) stNew
      have hseqTail : runTask p o (fuel - 2)
          (.stmt stN (.seq s fcIteGeNext fcSkip)) = .ex (.normal stNew) := by
        have ha : runTask p o (fuel - 2 - 1) (.stmt stN fcIteGeNext) =
            .ex (.normal stNew) := by
          rw [show fuel - 2 - 1 = fuel - 3 by omega]
          exact hiteRun
        have hb : runTask p o (fuel - 2 - 1) (.stmt stNew fcSkip) =
            .ex (.normal stNew) := by
          rw [show fuel - 2 - 1 = fuel - 3 by omega]
          exact hskipNew
        exact sc_stmt_seq p o (fuel - 2) (by omega) stN fcIteGeNext fcSkip
          stNew (.ex (.normal stNew)) ha hb
      have hdecl : runTask p o (fuel - 1)
          (.stmt st (.decl s .const 11 Ty.u64 nextExpr
            (.seq s fcIteGeNext fcSkip))) = .ex (.normal stNew) := by
        have hinit : runTask p o (fuel - 1 - 1) (.expr st nextExpr) =
            .ev (.ok (.scalar (.int false 64 (pos + 2))) st) := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]
          exact hnextRun
        have hbody : runTask p o (fuel - 1 - 1)
            (.stmt { st with env := ⟨11, .scalar (.int false 64 next), .const⟩ :: st.env }
              (.seq s fcIteGeNext fcSkip)) = .ex (.normal stNew) := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]
          simpa [hstNpush, stN, stNew, extraC] using hseqTail
        exact sc_stmt_decl p o (fuel - 1) (by omega) st .const 11 Ty.u64 nextExpr
          (.seq s fcIteGeNext fcSkip) (.scalar (.int false 64 next)) st
          (.ex (.normal stNew)) hinit hbody
      have hite : runTask p o fuel (.stmt st fcIteBackslash) =
          .ex (.normal stNew) := by
        have hh := sc_stmt_ite_true p o fuel (by omega) st condBack fcDeclNext
          (.seq s assignMaskMinus fcSkip) (.ex (.normal stNew))
          hcondTrue hdecl
        simpa [fcIteBackslash, fcDeclNext] using hh
      right
      right
      refine ⟨hc, hgeCondLT, ?_⟩
      dsimp only [clear]
      refine ⟨?_, ?_⟩
      · simpa [extraC] using hokC
      · simpa [st, stNew, extraC, clear, next] using hite
  · have hdecFalse : decide (c = 92) = false := decide_eq_false hc
    have hcondFalse : runTask p o (fuel - 1) (.expr st condBack) =
        .ev (.ok (.scalar (.bool false)) st) := by
      simpa [hdecFalse] using hcondRun
    have hminusEval : evalFCExpr p st maskMinusExpr =
        some (.scalar (.int false 32 (mask &&& (mask - 1)))) :=
      evalFC_maskMinusExpr p h7st hmask32 hmaskne
    have hminusRun : runTask p o (fuel - 3) (.expr st maskMinusExpr) =
        .ev (.ok (.scalar (.int false 32 (mask &&& (mask - 1)))) st) :=
      fc_run_expr p o (fuel - 3) st maskMinusExpr _ (by omega)
        (by fc_depth) hminusEval
    let stCtrl : State := fcState pbytes n i0 base0 mask0 pos0 base
      (mask &&& (mask - 1)) pos extra
    have hassign : runTask p o (fuel - 2) (.stmt st assignMaskMinus) =
        .ex (.normal stCtrl) := by
      have hrhs : runTask p o (fuel - 2 - 1) (.expr st maskMinusExpr) =
          .ev (.ok (.scalar (.int false 32 (mask &&& (mask - 1)))) st) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        exact hminusRun
      have henv := fcEnv_assign7 pbytes n i0 base0 mask0 pos0 base mask pos
        (mask &&& (mask - 1)) extra hextra
      have hh := sc_stmt_assign p o (fuel - 2) (by omega) st 7 maskMinusExpr
        (.scalar (.int false 32 (mask &&& (mask - 1)))) st
        (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base
          (mask &&& (mask - 1)) pos)
        hrhs (by simpa [st, fcState, maskVal] using henv)
      simpa [assignMaskMinus, st, stCtrl, fcState, maskVal] using hh
    have hskipCtrl : runTask p o (fuel - 2) (.stmt stCtrl fcSkip) =
        .ex (.normal stCtrl) := by
      simpa [fcSkip] using sc_stmt_skip p o (fuel - 2) (by omega) stCtrl
    have hseqCtrl : runTask p o (fuel - 1)
        (.stmt st (.seq s assignMaskMinus fcSkip)) = .ex (.normal stCtrl) := by
      have ha : runTask p o (fuel - 1 - 1) (.stmt st assignMaskMinus) =
          .ex (.normal stCtrl) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        exact hassign
      have hb : runTask p o (fuel - 1 - 1) (.stmt stCtrl fcSkip) =
          .ex (.normal stCtrl) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        exact hskipCtrl
      exact sc_stmt_seq p o (fuel - 1) (by omega) st assignMaskMinus fcSkip
        stCtrl (.ex (.normal stCtrl)) ha hb
    have hite : runTask p o fuel (.stmt st fcIteBackslash) =
        .ex (.normal stCtrl) := by
      have hh := sc_stmt_ite_false p o fuel (by omega) st condBack fcDeclNext
        (.seq s assignMaskMinus fcSkip) (.ex (.normal stCtrl))
        hcondFalse hseqCtrl
      simpa [fcIteBackslash] using hh
    left
    refine ⟨hc, ?_⟩
    simpa [st, stCtrl] using hite

private theorem run_fcGuardStmt
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hbase64 : base < 2 ^ 64) (hbase_safe : base + 32 < 2 ^ 64)
    (fuel : Nat) (hfuel : n + 600 ≤ fuel) :
    let st := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
    ((n < base + 32) ∧
      match tailCloseModel pbytes n base with
      | some q => ∃ st', runTask p o fuel
          (.stmt st (.ite s guardBase retTailStmt fcSkip)) =
          .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
          st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0
      | none => ∃ st', runTask p o fuel
          (.stmt st (.ite s guardBase retTailStmt fcSkip)) =
          .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
          st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0)
    ∨ (base + 32 ≤ n ∧
      runTask p o fuel (.stmt st (.ite s guardBase retTailStmt fcSkip)) =
        .ex (.normal st)) := by
  let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
  have h6 : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩ :=
    fcState_lookup6 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have h5 : Env.lookup st.env 5 = some ⟨5, nVal n, .const⟩ :=
    fcState_lookup5 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have hself : Env.lookup st.env 0 = some ⟨0, fcSelfVal, .const⟩ :=
    fcState_lookup0 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have hguardEval : evalFCExpr p st guardBase =
      some (.scalar (.bool (decide (n < base + 32)))) :=
    evalFC_guardBase p h6 h5 hbase64 hbase_safe
  have hguardRun : runTask p o (fuel - 1) (.expr st guardBase) =
      .ev (.ok (.scalar (.bool (decide (n < base + 32)))) st) :=
    fc_run_expr p o (fuel - 1) st guardBase _ (by omega)
      (by fc_depth) hguardEval
  by_cases hlt : n < base + 32
  · have hdecTrue : decide (n < base + 32) = true := decide_eq_true hlt
    have hcondTrue : runTask p o (fuel - 1) (.expr st guardBase) =
        .ev (.ok (.scalar (.bool true)) st) := by
      simpa [hdecTrue] using hguardRun
    have hheap : st.heap = parserDocHeap pbytes n i0 := rfl
    have hnext : st.nextAlloc = 0 := rfl
    have htailExpr := run_tailCallExpr p o hlayout hfunc0 hfunc1 hglob
      (st := st) (pbytes := pbytes) (n := n) (i0 := i0) (base := base)
      hheap hnext hself h6 (by omega) hi0 hbase64 (fuel - 2) (by omega)
    left
    refine ⟨hlt, ?_⟩
    cases hm : tailCloseModel pbytes n base with
    | some q =>
        have hexpr : runTask p o (fuel - 2) (.expr st tailCallExpr) =
            .ev (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { st with heap := parserDocHeap pbytes n i0 }) := by
          have hh := htailExpr
          rw [hm] at hh
          exact hh
        have hret : runTask p o (fuel - 1) (.stmt st retTailStmt) =
            .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { st with heap := parserDocHeap pbytes n i0 }) := by
          have hh := sc_stmt_ret p o (fuel - 1) (by omega) st tailCallExpr
            (.ok tailCloseRetTy (.scalar (.int false 64 q)))
            { st with heap := parserDocHeap pbytes n i0 }
            (by rw [show fuel - 1 - 1 = fuel - 2 by omega]; exact hexpr)
          simpa [retTailStmt] using hh
        have hite := sc_stmt_ite_true p o fuel (by omega) st guardBase
          retTailStmt fcSkip
          (.ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q)))
            { st with heap := parserDocHeap pbytes n i0 }))
          hcondTrue hret
        exact ⟨{ st with heap := parserDocHeap pbytes n i0 }, hite, rfl, rfl, rfl⟩
    | none =>
        have hexpr : runTask p o (fuel - 2) (.expr st tailCallExpr) =
            .ev (.ok (.err tailCloseRetTy refusedCode)
              { st with heap := tailCloseFailHeap pbytes n i0 }) := by
          have hh := htailExpr
          rw [hm] at hh
          exact hh
        have hret : runTask p o (fuel - 1) (.stmt st retTailStmt) =
            .ex (.returned (.err tailCloseRetTy refusedCode)
              { st with heap := tailCloseFailHeap pbytes n i0 }) := by
          have hh := sc_stmt_ret p o (fuel - 1) (by omega) st tailCallExpr
            (.err tailCloseRetTy refusedCode)
            { st with heap := tailCloseFailHeap pbytes n i0 }
            (by rw [show fuel - 1 - 1 = fuel - 2 by omega]; exact hexpr)
          simpa [retTailStmt] using hh
        have hite := sc_stmt_ite_true p o fuel (by omega) st guardBase
          retTailStmt fcSkip
          (.ex (.returned (.err tailCloseRetTy refusedCode)
            { st with heap := tailCloseFailHeap pbytes n i0 }))
          hcondTrue hret
        exact ⟨{ st with heap := tailCloseFailHeap pbytes n i0 }, hite, rfl, rfl, rfl⟩
  · have hge : base + 32 ≤ n := by omega
    have hdecFalse : decide (n < base + 32) = false := decide_eq_false hlt
    have hcondFalse : runTask p o (fuel - 1) (.expr st guardBase) =
        .ev (.ok (.scalar (.bool false)) st) := by
      simpa [hdecFalse] using hguardRun
    have hskip : runTask p o (fuel - 1) (.stmt st fcSkip) = .ex (.normal st) := by
      simpa [fcSkip] using sc_stmt_skip p o (fuel - 1) (by omega) st
    have hite := sc_stmt_ite_false p o fuel (by omega) st guardBase retTailStmt
      fcSkip (.ex (.normal st)) hcondFalse hskip
    right
    exact ⟨hge, hite⟩

private theorem run_fcIteCondCont
    (p : Program) (o : ExternOracle)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hn : n + 34 < 2 ^ 64) (hbase32 : base + 32 ≤ n)
    (hmasklt : mask < 2 ^ 32)
    (h10 : Env.lookup extra 10 = some ⟨10, .scalar (.bool false), .var⟩)
    (fuel : Nat) (hfuel : 1200 + n ≤ fuel) :
    ((decide (mask ≠ 0) = true) ∧
      runTask p o fuel
        (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
          fcIteCondCont) =
        .ex (.continued (fcState pbytes n i0 base0 mask0 pos0 base mask
          (base + ctzNatAux mask 32) extra)))
    ∨ ((mask = 0) ∧
      runTask p o fuel
        (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
          fcIteCondCont) =
        .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra))) := by
  let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
  have h7st : Env.lookup st.env 7 = some ⟨7, maskVal mask, .var⟩ :=
    fcState_lookup7 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have h10st : Env.lookup st.env 10 = some ⟨10, .scalar (.bool false), .var⟩ := by
    simp [st, fcState, lookup_append, h10]
  have hcondEval : evalFCExpr p st condCont =
      some (.scalar (.bool ((!false) && decide (mask ≠ 0)))) :=
    evalFC_condCont p h7st h10st hmasklt
  have hcondRun : runTask p o (fuel - 1) (.expr st condCont) =
      .ev (.ok (.scalar (.bool ((!false) && decide (mask ≠ 0)))) st) :=
    fc_run_expr p o (fuel - 1) st condCont _ (by omega)
      (by fc_depth) hcondEval
  have hmask32 := hmasklt
  by_cases hne : mask ≠ 0
  · have hdecTrue : decide (mask ≠ 0) = true := decide_eq_true hne
    have hcondTrue : runTask p o (fuel - 1) (.expr st condCont) =
        .ev (.ok (.scalar (.bool true)) st) := by
      simpa [hdecTrue] using hcondRun
    have h6st : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩ :=
      fcState_lookup6 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
    have hbaseadd : base + ctzNatAux mask 32 < 2 ^ 64 := by
      have hc := ctzNatAux_lt_of_pos_width mask 32
        (Nat.pos_of_ne_zero hne) hmasklt
      omega
    have hposCtzEval : evalFCExpr p st posCtzExpr =
        some (.scalar (.int false 64 (base + ctzNatAux mask 32))) :=
      evalFC_posCtzExpr p h6st h7st hmask32 hne hbaseadd
    have hposCtzRun : runTask p o (fuel - 3) (.expr st posCtzExpr) =
        .ev (.ok (.scalar (.int false 64 (base + ctzNatAux mask 32))) st) :=
      fc_run_expr p o (fuel - 3) st posCtzExpr _ (by omega)
        (by fc_depth) hposCtzEval
    let stP : State := fcState pbytes n i0 base0 mask0 pos0 base mask
      (base + ctzNatAux mask 32) extra
    have hassign : runTask p o (fuel - 2) (.stmt st assignPosCtz) =
        .ex (.normal stP) := by
      have hrhs : runTask p o (fuel - 2 - 1) (.expr st posCtzExpr) =
          .ev (.ok (.scalar (.int false 64 (base + ctzNatAux mask 32))) st) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        exact hposCtzRun
      have henv := fcEnv_assign8 pbytes n i0 base0 mask0 pos0 base mask pos
        (base + ctzNatAux mask 32) extra hextra
      have hh := sc_stmt_assign p o (fuel - 2) (by omega) st 8 posCtzExpr
        (.scalar (.int false 64 (base + ctzNatAux mask 32))) st
        (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base mask
          (base + ctzNatAux mask 32))
        hrhs (by simpa [st, fcState, maskVal, posVal] using henv)
      simpa [assignPosCtz, st, stP, fcState, maskVal, posVal] using hh
    have hcont : runTask p o (fuel - 2) (.stmt stP (.cont s)) =
        .ex (.continued stP) := by
      simpa using sc_stmt_cont p o (fuel - 2) (by omega) stP
    have hseq : runTask p o (fuel - 1)
        (.stmt st (.seq s assignPosCtz (.cont s))) = .ex (.continued stP) := by
      have ha : runTask p o (fuel - 1 - 1) (.stmt st assignPosCtz) =
          .ex (.normal stP) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        exact hassign
      have hb : runTask p o (fuel - 1 - 1) (.stmt stP (.cont s)) =
          .ex (.continued stP) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        exact hcont
      exact sc_stmt_seq p o (fuel - 1) (by omega) st assignPosCtz (.cont s)
        stP (.ex (.continued stP)) ha hb
    have hite := sc_stmt_ite_true p o fuel (by omega) st condCont
      (.seq s assignPosCtz (.cont s)) fcSkip (.ex (.continued stP))
      hcondTrue hseq
    left
    refine ⟨hdecTrue, ?_⟩
    simpa [st, stP, fcIteCondCont] using hite
  · have hmask0 : mask = 0 := by omega
    have hdecFalse : decide (mask ≠ 0) = false := decide_eq_false hne
    have hcondFalse : runTask p o (fuel - 1) (.expr st condCont) =
        .ev (.ok (.scalar (.bool false)) st) := by
      simpa [hdecFalse] using hcondRun
    have hskip : runTask p o (fuel - 1) (.stmt st fcSkip) = .ex (.normal st) := by
      simpa [fcSkip] using sc_stmt_skip p o (fuel - 1) (by omega) st
    have hite := sc_stmt_ite_false p o fuel (by omega) st condCont
      (.seq s assignPosCtz (.cont s)) fcSkip (.ex (.normal st))
      hcondFalse hskip
    right
    refine ⟨hmask0, ?_⟩
    simpa [st, fcIteCondCont] using hite

private theorem run_fcIteAdvance
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hbase32 : base + 32 ≤ n)
    (a : Bool)
    (h10 : Env.lookup extra 10 = some ⟨10, .scalar (.bool a), .var⟩)
    (fuel : Nat) (hfuel : 1500 + n ≤ fuel) :
    let st := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
    ((a = true ∧ n < base + 32 ∧
      match tailCloseModel pbytes n base with
      | some q => ∃ st', runTask p o fuel (.stmt st fcIteAdvance) =
          .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
          st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0
      | none => ∃ st', runTask p o fuel (.stmt st fcIteAdvance) =
          .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
          st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0)
    ∨ (a = true ∧ base + 32 ≤ n ∧
      runTask p o fuel (.stmt st fcIteAdvance) = .ex (.normal st))
    ∨ (a = false ∧ n < base + 64 ∧
      match tailCloseModel pbytes n (base + 32) with
      | some q =>
          ∃ st',
            runTask p o fuel (.stmt st fcIteAdvance) =
              .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
            st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0
      | none =>
          ∃ st',
            runTask p o fuel (.stmt st fcIteAdvance) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
            st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0)
    ∨ (a = false ∧ base + 64 ≤ n ∧
      runTask p o fuel (.stmt st fcIteAdvance) =
        .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 (base + 32) mask pos extra)))) := by
  let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
  have h10st : Env.lookup st.env 10 = some ⟨10, .scalar (.bool a), .var⟩ := by
    simp [st, fcState, lookup_append, h10]
  have hcondEval : evalFCExpr p st condAdvance = some (.scalar (.bool a)) := by
    simpa [condAdvance, advLocE] using
      evalFC_local p st 10 Ty.bool ⟨10, .scalar (.bool a), .var⟩ h10st
  have hcondRun : runTask p o (fuel - 1) (.expr st condAdvance) =
      .ev (.ok (.scalar (.bool a)) st) :=
    fc_run_expr p o (fuel - 1) st condAdvance _ (by omega)
      (by fc_depth) hcondEval
  have hbase64 : base < 2 ^ 64 := by omega
  have hbase_safe : base + 32 < 2 ^ 64 := by omega
  have hbase64_2 : base + 64 < 2 ^ 64 := by omega
  have hb1_64 : base + 32 < 2 ^ 64 := hbase_safe
  have hb1_safe : (base + 32) + 32 < 2 ^ 64 := by omega
  by_cases ha : a = true
  · have hcondTrue : runTask p o (fuel - 1) (.expr st condAdvance) =
        .ev (.ok (.scalar (.bool true)) st) := by
      simpa [ha] using hcondRun
    have hg := run_fcGuardStmt p o hlayout hfunc0 hfunc1 hglob pbytes n i0
      base0 mask0 pos0 base mask pos extra hextra hn hi0 hbase64 hbase_safe
      (fuel - 2) (by omega)
    rcases hg with hgT | hgF
    · obtain ⟨hlt, htail⟩ := hgT
      left
      refine ⟨ha, hlt, ?_⟩
      cases hm : tailCloseModel pbytes n base with
      | some q =>
          rw [hm] at htail
          obtain ⟨st', hiteG, hheap, hdef, hnext⟩ := htail
          have hskip : runTask p o (fuel - 2)
              (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra) fcSkip) =
              .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)) := by
            simpa [fcSkip] using sc_stmt_skip p o (fuel - 2) (by omega) st
          have hseq : runTask p o (fuel - 1)
              (.stmt st (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
              .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') := by
            have ha' : runTask p o (fuel - 1 - 1)
                (.stmt st (.ite s guardBase retTailStmt fcSkip)) =
                .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') := by
              rw [show fuel - 1 - 1 = fuel - 2 by omega]
              simpa [st] using hiteG
            exact sc_stmt_seq_returned p o (fuel - 1) (by omega) st
              (.ite s guardBase retTailStmt fcSkip) fcSkip _ st' ha'
          have hite := sc_stmt_ite_true p o fuel (by omega) st condAdvance
            (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)
            (.seq s assignBaseAdd32 (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))
            (.ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st'))
            hcondTrue hseq
          refine ⟨st', ?_, hheap, hdef, hnext⟩
          simpa [fcIteAdvance, st] using hite
      | none =>
          rw [hm] at htail
          obtain ⟨st', hiteG, hheap, hdef, hnext⟩ := htail
          have hseq : runTask p o (fuel - 1)
              (.stmt st (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
            have ha' : runTask p o (fuel - 1 - 1)
                (.stmt st (.ite s guardBase retTailStmt fcSkip)) =
                .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
              rw [show fuel - 1 - 1 = fuel - 2 by omega]
              simpa [st] using hiteG
            exact sc_stmt_seq_returned p o (fuel - 1) (by omega) st
              (.ite s guardBase retTailStmt fcSkip) fcSkip _ st' ha'
          have hite := sc_stmt_ite_true p o fuel (by omega) st condAdvance
            (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)
            (.seq s assignBaseAdd32 (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))
            (.ex (.returned (.err tailCloseRetTy refusedCode) st'))
            hcondTrue hseq
          refine ⟨st', ?_, hheap, hdef, hnext⟩
          simpa [fcIteAdvance, st] using hite
    · obtain ⟨hge, hiteG⟩ := hgF
      right
      left
      refine ⟨ha, hge, ?_⟩
      have hskip : runTask p o (fuel - 2) (.stmt st fcSkip) = .ex (.normal st) := by
        simpa [fcSkip] using sc_stmt_skip p o (fuel - 2) (by omega) st
      have hseq : runTask p o (fuel - 1)
          (.stmt st (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
          .ex (.normal st) := by
        have ha' : runTask p o (fuel - 1 - 1)
            (.stmt st (.ite s guardBase retTailStmt fcSkip)) = .ex (.normal st) := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]
          simpa [st] using hiteG
        exact sc_stmt_seq p o (fuel - 1) (by omega) st
          (.ite s guardBase retTailStmt fcSkip) fcSkip st (.ex (.normal st))
          ha' (by rw [show fuel - 1 - 1 = fuel - 2 by omega]; exact hskip)
      have hite := sc_stmt_ite_true p o fuel (by omega) st condAdvance
        (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)
        (.seq s assignBaseAdd32 (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))
        (.ex (.normal st)) hcondTrue hseq
      simpa [fcIteAdvance, st] using hite
  · have haf : a = false := by cases a <;> simp_all
    have hcondFalse : runTask p o (fuel - 1) (.expr st condAdvance) =
        .ev (.ok (.scalar (.bool false)) st) := by
      simpa [haf] using hcondRun
    have h6st : Env.lookup st.env 6 = some ⟨6, baseVal base, .var⟩ :=
      fcState_lookup6 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
    have hbaseAddEval : evalFCExpr p st baseAdd32Expr =
        some (.scalar (.int false 64 (base + 32))) :=
      evalFC_baseAdd32 p h6st hbase64 hbase_safe
    have hbaseAddRun : runTask p o (fuel - 3) (.expr st baseAdd32Expr) =
        .ev (.ok (.scalar (.int false 64 (base + 32))) st) :=
      fc_run_expr p o (fuel - 3) st baseAdd32Expr _ (by omega)
        (by fc_depth) hbaseAddEval
    let stB : State := fcState pbytes n i0 base0 mask0 pos0 (base + 32) mask pos extra
    have hassign : runTask p o (fuel - 2) (.stmt st assignBaseAdd32) =
        .ex (.normal stB) := by
      have hrhs : runTask p o (fuel - 2 - 1) (.expr st baseAdd32Expr) =
          .ev (.ok (.scalar (.int false 64 (base + 32))) st) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        exact hbaseAddRun
      have henv := fcEnv_assign6 pbytes n i0 base0 mask0 pos0 base mask pos
        (base + 32) extra hextra
      have hh := sc_stmt_assign p o (fuel - 2) (by omega) st 6 baseAdd32Expr
        (.scalar (.int false 64 (base + 32))) st
        (extra ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 (base + 32) mask pos)
        hrhs (by simpa [st, fcState, baseVal] using henv)
      simpa [assignBaseAdd32, st, stB, fcState, baseVal] using hh
    have hg := run_fcGuardStmt p o hlayout hfunc0 hfunc1 hglob pbytes n i0
      base0 mask0 pos0 (base + 32) mask pos extra hextra hn hi0
      hb1_64 hb1_safe (fuel - 3) (by omega)
    rcases hg with hgT | hgF
    · obtain ⟨hlt, htail⟩ := hgT
      have htail' := htail
      right
      right
      left
      refine ⟨haf, hlt, ?_⟩
      cases hm : tailCloseModel pbytes n (base + 32) with
      | some q =>
          rw [hm] at htail'
          obtain ⟨st', hiteG, hheap, hdef, hnext⟩ := htail'
          have hskip : runTask p o (fuel - 3) (.stmt stB fcSkip) = .ex (.normal stB) := by
            simpa [fcSkip] using sc_stmt_skip p o (fuel - 3) (by omega) stB
          have hseq2 : runTask p o (fuel - 2)
              (.stmt stB (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
              .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') := by
            have ha' : runTask p o (fuel - 2 - 1)
                (.stmt stB (.ite s guardBase retTailStmt fcSkip)) =
                .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') := by
              rw [show fuel - 2 - 1 = fuel - 3 by omega]
              simpa [stB] using hiteG
            exact sc_stmt_seq_returned p o (fuel - 2) (by omega) stB
              (.ite s guardBase retTailStmt fcSkip) fcSkip _ st' ha'
          have hseq1 : runTask p o (fuel - 1)
              (.stmt st (.seq s assignBaseAdd32
                (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))) =
              .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') := by
            have ha' : runTask p o (fuel - 1 - 1) (.stmt st assignBaseAdd32) =
                .ex (.normal stB) := by
              rw [show fuel - 1 - 1 = fuel - 2 by omega]
              exact hassign
            have hb' : runTask p o (fuel - 1 - 1)
                (.stmt stB (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
                .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') := by
              rw [show fuel - 1 - 1 = fuel - 2 by omega]
              exact hseq2
            exact sc_stmt_seq p o (fuel - 1) (by omega) st assignBaseAdd32
              (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip) stB
              (.ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st'))
              ha' hb'
          have hite := sc_stmt_ite_false p o fuel (by omega) st condAdvance
            (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)
            (.seq s assignBaseAdd32
              (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))
            (.ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st'))
            hcondFalse hseq1
          refine ⟨st', ?_, hheap, hdef, hnext⟩
          simpa [fcIteAdvance, st] using hite
      | none =>
          rw [hm] at htail'
          obtain ⟨st', hiteG, hheap, hdef, hnext⟩ := htail'
          have hseq2 : runTask p o (fuel - 2)
              (.stmt stB (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
            have ha' : runTask p o (fuel - 2 - 1)
                (.stmt stB (.ite s guardBase retTailStmt fcSkip)) =
                .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
              rw [show fuel - 2 - 1 = fuel - 3 by omega]
              simpa [stB] using hiteG
            exact sc_stmt_seq_returned p o (fuel - 2) (by omega) stB
              (.ite s guardBase retTailStmt fcSkip) fcSkip _ st' ha'
          have hseq1 : runTask p o (fuel - 1)
              (.stmt st (.seq s assignBaseAdd32
                (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
            have ha' : runTask p o (fuel - 1 - 1) (.stmt st assignBaseAdd32) =
                .ex (.normal stB) := by
              rw [show fuel - 1 - 1 = fuel - 2 by omega]
              exact hassign
            have hb' : runTask p o (fuel - 1 - 1)
                (.stmt stB (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
                .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
              rw [show fuel - 1 - 1 = fuel - 2 by omega]
              exact hseq2
            exact sc_stmt_seq p o (fuel - 1) (by omega) st assignBaseAdd32
              (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip) stB
              (.ex (.returned (.err tailCloseRetTy refusedCode) st'))
              ha' hb'
          have hite := sc_stmt_ite_false p o fuel (by omega) st condAdvance
            (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)
            (.seq s assignBaseAdd32
              (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))
            (.ex (.returned (.err tailCloseRetTy refusedCode) st'))
            hcondFalse hseq1
          refine ⟨st', ?_, hheap, hdef, hnext⟩
          simpa [fcIteAdvance, st] using hite
    · obtain ⟨hge, hiteG⟩ := hgF
      right
      right
      right
      refine ⟨haf, hge, ?_⟩
      have hskip : runTask p o (fuel - 3) (.stmt stB fcSkip) = .ex (.normal stB) := by
        simpa [fcSkip] using sc_stmt_skip p o (fuel - 3) (by omega) stB
      have hseq2 : runTask p o (fuel - 2)
          (.stmt stB (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
          .ex (.normal stB) := by
        have ha' : runTask p o (fuel - 2 - 1)
            (.stmt stB (.ite s guardBase retTailStmt fcSkip)) = .ex (.normal stB) := by
          rw [show fuel - 2 - 1 = fuel - 3 by omega]
          simpa [stB] using hiteG
        exact sc_stmt_seq p o (fuel - 2) (by omega) stB
          (.ite s guardBase retTailStmt fcSkip) fcSkip stB (.ex (.normal stB))
          ha' (by rw [show fuel - 2 - 1 = fuel - 3 by omega]; exact hskip)
      have hseq1 : runTask p o (fuel - 1)
          (.stmt st (.seq s assignBaseAdd32
            (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))) =
          .ex (.normal stB) := by
        have ha' : runTask p o (fuel - 1 - 1) (.stmt st assignBaseAdd32) =
            .ex (.normal stB) := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]
          exact hassign
        have hb' : runTask p o (fuel - 1 - 1)
            (.stmt stB (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
            .ex (.normal stB) := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]
          exact hseq2
        exact sc_stmt_seq p o (fuel - 1) (by omega) st assignBaseAdd32
          (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip) stB
          (.ex (.normal stB)) ha' hb'
      have hite := sc_stmt_ite_false p o fuel (by omega) st condAdvance
        (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)
        (.seq s assignBaseAdd32
          (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))
        (.ex (.normal stB)) hcondFalse hseq1
      simpa [fcIteAdvance, st, stB] using hite

/-! ## Block-mask to tail-scan refinement helpers -/

private theorem fcBlockMask_notQuoteBackslash (pbytes : Nat -> UInt8) (base i : Nat)
    (hi : i < 32) (hbit : Nat.testBit (fcBlockMask pbytes base) i = false) :
    pbytes (base + i) ≠ 0x22 ∧ pbytes (base + i) ≠ 0x5C := by
  rw [fcBlockMask_testBit pbytes base i hi] at hbit
  have hcond : ¬ ((pbytes (base + i)).toNat = 0x22 ∨
      (pbytes (base + i)).toNat = 0x5C ∨ (pbytes (base + i)).toNat < 0x20) :=
    of_decide_eq_false hbit
  constructor
  · intro hq
    exact hcond (Or.inl (by rw [hq]; rfl))
  · intro hb
    exact hcond (Or.inr (Or.inl (by rw [hb]; rfl)))

private theorem fcKeepFrom_zero_bit (k j : Nat) (hj : j < k) (hk : k ≤ 32) :
    Nat.testBit (fcKeepFrom k) j = false := by
  rw [fcKeepFrom_testBit k j hk]
  have hnot : ¬ (k ≤ j ∧ j < 32) := by omega
  simp [hnot]

private theorem tailCloseModel_skip_block_bits
    (pbytes : Nat -> UInt8) (n base k stop : Nat)
    (hbase32 : base + 32 ≤ n)
    (hk : k ≤ 32) (hlo : base + k ≤ stop) (hhi : stop ≤ base + 32)
    (hbit : ∀ j, k ≤ j -> j < stop - base ->
      Nat.testBit (fcBlockMask pbytes base) j = false) :
    tailCloseModel pbytes n (base + k) = tailCloseModel pbytes n stop := by
  apply tailCloseModel_skip_range pbytes n (base + k) stop hlo (by omega)
  intro j hj1 hj2
  have hge : k ≤ j - base := by omega
  have hlt : j - base < stop - base := by omega
  have hlt32 : j - base < 32 := by omega
  have hnb := fcBlockMask_notQuoteBackslash pbytes base (j - base) hlt32
    (hbit (j - base) hge hlt)
  have hj : base + (j - base) = j := by omega
  simpa [hj] using hnb

private theorem le_ctz_of_mask_eq (block mask k : Nat)
    (hmasklt : mask < 2 ^ 32)
    (hmask : mask = block &&& fcKeepFrom k)
    (hne : mask ≠ 0) (hk : k ≤ 32) :
    k ≤ ctzNatAux mask 32 := by
  by_cases hle : k ≤ ctzNatAux mask 32
  · exact hle
  · exfalso
    have hlt : ctzNatAux mask 32 < k := by omega
    have hpos : 0 < mask := Nat.pos_of_ne_zero hne
    have hspec := ctzNatAux_testBit_spec mask 32 hpos hmasklt
    have hkeep := fcKeepFrom_zero_bit k (ctzNatAux mask 32) hlt hk
    have hcong := congrArg
      (fun x => Nat.testBit x (ctzNatAux mask 32)) hmask
    have hfalse : Nat.testBit mask (ctzNatAux mask 32) = false := by
      rw [hcong, Nat.testBit_and, hkeep, Bool.and_false]
    have htrue : Nat.testBit mask (ctzNatAux mask 32) = true := hspec.1
    rw [htrue] at hfalse
    exact absurd hfalse (by simp)

private theorem tailCloseModel_skip_to_ctz
    (pbytes : Nat -> UInt8) (n base k mask : Nat)
    (hbase32 : base + 32 ≤ n) (hk : k ≤ 32)
    (hmask : mask = fcBlockMask pbytes base &&& fcKeepFrom k)
    (hmasklt : mask < 2 ^ 32) (hne : mask ≠ 0) :
    tailCloseModel pbytes n (base + k) =
      tailCloseModel pbytes n (base + ctzNatAux mask 32) := by
  have hkc := le_ctz_of_mask_eq (fcBlockMask pbytes base) mask k hmasklt hmask hne hk
  have hpos : 0 < mask := Nat.pos_of_ne_zero hne
  have hctzlt := ctzNatAux_lt_of_pos_width mask 32 hpos hmasklt
  have hspec := ctzNatAux_testBit_spec mask 32 hpos hmasklt
  apply tailCloseModel_skip_block_bits pbytes n base k (base + ctzNatAux mask 32)
    hbase32 hk (by omega) (by omega)
  intro j hj1 hj2
  have hj32 : j < 32 := by omega
  have hjctz : j < ctzNatAux mask 32 := by omega
  have hkeep : Nat.testBit (fcKeepFrom k) j = true := by
    rw [fcKeepFrom_testBit k j hk]
    have hc : k ≤ j ∧ j < 32 := by omega
    simp [hc]
  have hbitm : Nat.testBit mask j = false := hspec.2 j hjctz
  rw [hmask, Nat.testBit_and, hkeep] at hbitm
  simpa using hbitm

private theorem tailCloseModel_skip_zero_block
    (pbytes : Nat -> UInt8) (n base k : Nat)
    (hbase32 : base + 32 ≤ n) (hk : k ≤ 32)
    (hzero : fcBlockMask pbytes base &&& fcKeepFrom k = 0) :
    tailCloseModel pbytes n (base + k) =
      tailCloseModel pbytes n (base + 32) := by
  apply tailCloseModel_skip_block_bits pbytes n base k (base + 32)
    hbase32 hk (by omega) (by omega)
  intro j hj1 hj2
  have hj_lt32 : j < 32 := by omega
  have hkeep : Nat.testBit (fcKeepFrom k) j = true := by
    rw [fcKeepFrom_testBit k j hk]
    have hc : k ≤ j ∧ j < 32 := by omega
    simp [hc]
  have hzeroBit : Nat.testBit (fcBlockMask pbytes base &&& fcKeepFrom k) j = false := by
    rw [hzero]
    exact Nat.testBit_lt_two_pow (Nat.two_pow_pos j)
  rw [Nat.testBit_and, hkeep] at hzeroBit
  simpa using hzeroBit

private theorem fcBlockMask_keepFrom_zero (pbytes : Nat -> UInt8) (base : Nat) :
    fcBlockMask pbytes base &&& fcKeepFrom 0 = fcBlockMask pbytes base := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : j < 32
  · have hkeep : Nat.testBit (fcKeepFrom 0) j = true := by
      rw [fcKeepFrom_testBit 0 j (by decide)]
      have hc : 0 ≤ j ∧ j < 32 := by omega
      simp [hc]
    simp [hkeep]
  · have hbm : Nat.testBit (fcBlockMask pbytes base) j = false := by
      apply Nat.testBit_lt_two_pow
      have hlt := specialMaskModel_lt (fun i => pbytes (base + i))
      exact Nat.lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
    rw [hbm]
    simp

private theorem tailCloseModel_of_block_ctz
    (pbytes : Nat -> UInt8) (n base mask pos : Nat)
    (hbase32 : base + 32 ≤ n)
    (hmask : mask = fcBlockMask pbytes base)
    (hpos : pos = base + ctzNatAux mask 32)
    (hne : mask ≠ 0) :
    tailCloseModel pbytes n base = tailCloseModel pbytes n pos := by
  have hbm_lt : fcBlockMask pbytes base < 2 ^ 32 :=
    specialMaskModel_lt (fun i => pbytes (base + i))
  have hmasklt : mask < 2 ^ 32 := by rw [hmask]; exact hbm_lt
  have hk := tailCloseModel_skip_to_ctz pbytes n base 0 mask hbase32 (by decide)
    (by rw [hmask, fcBlockMask_keepFrom_zero]) hmasklt hne
  have h0 : base + 0 = base := by omega
  rw [h0] at hk
  rw [← hpos] at hk
  exact hk

private theorem tailCloseModel_fcSkipBlocks_eq
    (pbytes : Nat -> UInt8) (n base : Nat) (hbase32 : base + 32 ≤ n) :
    tailCloseModel pbytes n base =
      tailCloseModel pbytes n (fcSkipBlocks pbytes n base) := by
  have aux : ∀ k base, n - base = k -> base + 32 ≤ n ->
      tailCloseModel pbytes n base =
        tailCloseModel pbytes n (fcSkipBlocks pbytes n base) := by
    intro k
    refine Nat.strongRecOn k (fun k ih => ?_)
    intro base hk hb
    by_cases hcond : base + 32 ≤ n ∧ fcBlockMask pbytes base = 0
    · have hstep := fcSkipBlocks_step pbytes n base hcond
      rw [hstep]
      have hskip : tailCloseModel pbytes n base =
          tailCloseModel pbytes n (base + 32) := by
        apply tailCloseModel_skip_range pbytes n base (base + 32) (by omega) (by omega)
        intro j hj1 hj2
        have hoff : j - base < 32 := by omega
        have hbm := fcBlockMask_zero_safe pbytes base (j - base) hoff hcond.2
        have hj : base + (j - base) = j := by omega
        simpa [hj] using hbm
      rw [hskip]
      by_cases hle64 : base + 64 ≤ n
      · apply ih (n - (base + 32)) (by omega) (base + 32) rfl (by omega)
      · have hstop32 : fcSkipBlocks pbytes n (base + 32) = base + 32 := by
          apply fcSkipBlocks_stop
          intro hc
          omega
        rw [hstop32]
    · have hstop := fcSkipBlocks_stop pbytes n base hcond
      rw [hstop]
  exact aux (n - base) base rfl hbase32

private theorem run_fcDeclP
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hfunc2 : p.func? 2 = some specialMaskId2Func)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hbase32 : base + 32 ≤ n)
    (fuel : Nat) (hfuel : 2500 + n + (n - base) ≤ fuel) :
    let st := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
    (match tailCloseModel pbytes n base with
     | some q => ∃ st', runTask p o fuel (.stmt st fcDeclP) =
          .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
          st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0
     | none => ∃ st', runTask p o fuel (.stmt st fcDeclP) =
          .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
          st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0)
    ∨ (∃ base' mask' pos' extra',
          runTask p o fuel (.stmt st fcDeclP) =
            .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 base' mask' pos' extra')) ∧
          fcInv pbytes n base' mask' pos' ∧ fcExtraOk extra' ∧
          base ≤ base' ∧
          tailCloseModel pbytes n base = tailCloseModel pbytes n pos') := by
  let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
  have hbase64 : base < 2 ^ 64 := by omega
  have h4 := fcState_lookup4 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have h6 := fcState_lookup6 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have hptrEval : evalFCExpr p st ptrAddrExpr =
      some (.manyPtr (fcPtrAt base) Ty.u8) :=
    evalFC_ptrAddrExpr p h4 h6 hbase64
  let vptr : Val := .manyPtr (fcPtrAt base) Ty.u8
  have hptrRun : runTask p o (fuel - 1) (.expr st ptrAddrExpr) =
      .ev (.ok vptr st) :=
    fc_run_expr p o (fuel - 1) st ptrAddrExpr vptr (by omega)
      (by fc_depth) hptrEval
  let extra11 : Env := ⟨11, vptr, .const⟩ :: extra
  have hextra11 : fcExtraOk extra11 := fcExtraOk_cons hextra (by decide)
  let st11 : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra11
  have hst11 : { st with env := ⟨11, vptr, .const⟩ :: st.env } = st11 := by
    simpa [st, st11, extra11] using
      fcState_push pbytes n i0 base0 mask0 pos0 base mask pos extra 11 vptr .const
  have hloc11 : Env.lookup st11.env 11 = some ⟨11, vptr, .const⟩ := by
    simp [st11, extra11, fcState, Env.lookup]
  have hmaskRunExpr : runTask p o (fuel - 3)
      (.expr st11 (maskCallExpr 11)) =
      .ev (.ok (.scalar (.int false 32 (fcBlockMask pbytes base))) st11) :=
    run_maskCallExpr p o hfunc2 hloc11 (by rfl) hbase32 (fuel - 3) (by omega)
  let maskB0 : Nat := fcBlockMask pbytes base
  let st2 : State := fcState pbytes n i0 base0 mask0 pos0 base maskB0 pos extra11
  have henvMask := fcEnv_assign7 pbytes n i0 base0 mask0 pos0 base mask pos
    maskB0 extra11 hextra11
  have hassignMask : runTask p o (fuel - 2)
      (.stmt st11 (assignMaskCall 11)) = .ex (.normal st2) := by
    have hrhs : runTask p o (fuel - 2 - 1)
        (.expr st11 (maskCallExpr 11)) =
        .ev (.ok (.scalar (.int false 32 maskB0)) st11) := by
      rw [show fuel - 2 - 1 = fuel - 3 by omega]
      simpa [maskB0] using hmaskRunExpr
    have hassign := sc_stmt_assign p o (fuel - 2) (by omega) st11 7
      (maskCallExpr 11) (.scalar (.int false 32 maskB0)) st11
      (extra11 ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 base maskB0 pos)
      hrhs (by simpa [st11, fcState, maskVal] using henvMask)
    simpa [assignMaskCall, st11, st2, fcState, maskVal] using hassign
  have hInner := run_fcInnerWhile p o hlayout hfunc0 hfunc1 hfunc2 hglob
    pbytes n i0 base0 mask0 pos0 base maskB0 pos extra11 hextra11
    hn hi0 hbase32 rfl (fuel - 4) (by omega)
  let b : Nat := fcSkipBlocks pbytes n base
  have hwhileEq : runTask p o (fuel - 3) (.stmt st2 fcInnerWhile) =
      runTask p o (fuel - 4)
        (.loop st2 condMaskZero none fcInnerWhileBody) := by
    have h := sc_stmt_while p o (fuel - 3) (by omega) st2 condMaskZero
      none fcInnerWhileBody
    rw [show fuel - 3 - 1 = fuel - 4 by omega] at h
    simpa [fcInnerWhile, s] using h
  let body2 : Stmt := .seq s fcInnerWhile (.seq s assignPosCtz fcSkip)
  let body1 : Stmt := .seq s (assignMaskCall 11) body2
  cases hInner with
  | inl hNorm =>
      obtain ⟨hb32', hbne', extraB, hloopNorm, hextraB⟩ := hNorm
      let maskB : Nat := fcBlockMask pbytes b
      let stB : State := fcState pbytes n i0 base0 mask0 pos0 b maskB pos extraB
      have hInnerStmtNorm : runTask p o (fuel - 3) (.stmt st2 fcInnerWhile) =
          .ex (.normal stB) := by
        rw [hwhileEq]
        simpa [b, maskB, stB] using hloopNorm
      have h6B := fcState_lookup6 pbytes n i0 base0 mask0 pos0 b maskB pos extraB hextraB
      have h7B := fcState_lookup7 pbytes n i0 base0 mask0 pos0 b maskB pos extraB hextraB
      have hmaskltB : maskB < 2 ^ 32 :=
        specialMaskModel_lt (fun i => pbytes (b + i))
      have hbposlt : b + ctzNatAux maskB 32 < 2 ^ 64 := by
        have hc := ctzNatAux_lt_of_pos_width maskB 32
          (Nat.pos_of_ne_zero hbne') hmaskltB
        omega
      have hposEval : evalFCExpr p stB posCtzExpr =
          some (.scalar (.int false 64 (b + ctzNatAux maskB 32))) :=
        evalFC_posCtzExpr p h6B h7B hmaskltB hbne' hbposlt
      let pos' : Nat := b + ctzNatAux maskB 32
      have hposRun : runTask p o (fuel - 5) (.expr stB posCtzExpr) =
          .ev (.ok (.scalar (.int false 64 pos')) stB) :=
        fc_run_expr p o (fuel - 5) stB posCtzExpr
          (.scalar (.int false 64 pos')) (by omega) (by fc_depth) hposEval
      let stP : State := fcState pbytes n i0 base0 mask0 pos0 b maskB pos' extraB
      have henvPos := fcEnv_assign8 pbytes n i0 base0 mask0 pos0 b maskB pos
        pos' extraB hextraB
      have hassignPos : runTask p o (fuel - 4) (.stmt stB assignPosCtz) =
          .ex (.normal stP) := by
        have hrhs : runTask p o (fuel - 4 - 1) (.expr stB posCtzExpr) =
            .ev (.ok (.scalar (.int false 64 pos')) stB) := by
          rw [show fuel - 4 - 1 = fuel - 5 by omega]
          exact hposRun
        have hassign := sc_stmt_assign p o (fuel - 4) (by omega) stB 8
          posCtzExpr (.scalar (.int false 64 pos')) stB
          (extraB ++ fcBaseEnv pbytes n i0 base0 mask0 pos0 b maskB pos')
          hrhs (by simpa [stB, fcState, posVal] using henvPos)
        simpa [assignPosCtz, stB, stP, fcState, posVal] using hassign
      have hskipP : runTask p o (fuel - 4) (.stmt stP fcSkip) =
          .ex (.normal stP) := by
        simpa [fcSkip] using sc_stmt_skip p o (fuel - 4) (by omega) stP
      have hbody3 : runTask p o (fuel - 3)
          (.stmt stB (.seq s assignPosCtz fcSkip)) =
          .ex (.normal stP) := by
        have ha : runTask p o (fuel - 3 - 1) (.stmt stB assignPosCtz) =
            .ex (.normal stP) := by
          rw [show fuel - 3 - 1 = fuel - 4 by omega]
          exact hassignPos
        have hb : runTask p o (fuel - 3 - 1) (.stmt stP fcSkip) =
            .ex (.normal stP) := by
          rw [show fuel - 3 - 1 = fuel - 4 by omega]
          exact hskipP
        exact sc_stmt_seq p o (fuel - 3) (by omega) stB assignPosCtz
          fcSkip stP (.ex (.normal stP)) ha hb
      have hbody2 : runTask p o (fuel - 2) (.stmt st2 body2) =
          .ex (.normal stP) := by
        have ha : runTask p o (fuel - 2 - 1) (.stmt st2 fcInnerWhile) =
            .ex (.normal stB) := by
          rw [show fuel - 2 - 1 = fuel - 3 by omega]
          exact hInnerStmtNorm
        have hb : runTask p o (fuel - 2 - 1)
            (.stmt stB (.seq s assignPosCtz fcSkip)) =
            .ex (.normal stP) := by
          rw [show fuel - 2 - 1 = fuel - 3 by omega]
          exact hbody3
        exact sc_stmt_seq p o (fuel - 2) (by omega) st2 fcInnerWhile
          (.seq s assignPosCtz fcSkip) stB (.ex (.normal stP)) ha hb
      have hbody1 : runTask p o (fuel - 1) (.stmt st11 body1) =
          .ex (.normal stP) := by
        have ha : runTask p o (fuel - 1 - 1)
            (.stmt st11 (assignMaskCall 11)) = .ex (.normal st2) := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]
          exact hassignMask
        have hb : runTask p o (fuel - 1 - 1) (.stmt st2 body2) =
            .ex (.normal stP) := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]
          exact hbody2
        exact sc_stmt_seq p o (fuel - 1) (by omega) st11
          (assignMaskCall 11) body2 st2 (.ex (.normal stP)) ha hb
      have hdecl : runTask p o fuel (.stmt st fcDeclP) =
          .ex (.normal stP) := by
        have hbody1' : runTask p o (fuel - 1)
            (.stmt { st with env := ⟨11, vptr, .const⟩ :: st.env } body1) =
            .ex (.normal stP) := by
          rw [hst11]
          exact hbody1
        have h := sc_stmt_decl p o fuel (by omega) st .const 11 docTy
          ptrAddrExpr body1 vptr st (.ex (.normal stP)) hptrRun hbody1'
        simpa [fcDeclP, body1, body2, fcInnerWhile] using h
      have hinvP : fcInv pbytes n b maskB pos' :=
        fcInv_of_block pbytes n b maskB pos' hb32' rfl hbne' rfl
      have hle : base ≤ b := (fcSkipBlocks_props pbytes n base hbase32).1
      have htail : tailCloseModel pbytes n base = tailCloseModel pbytes n pos' := by
        calc
          tailCloseModel pbytes n base = tailCloseModel pbytes n b :=
            tailCloseModel_fcSkipBlocks_eq pbytes n base hbase32
          _ = tailCloseModel pbytes n pos' :=
            tailCloseModel_of_block_ctz pbytes n b maskB pos' hb32' rfl rfl hbne'
      right
      refine ⟨b, maskB, pos', extraB, ?_, hinvP, hextraB, hle, htail⟩
      simpa [st, b, maskB, pos', stP] using hdecl
  | inr hRet =>
      obtain ⟨hgt, hretMatch⟩ := hRet
      have hskipEq : tailCloseModel pbytes n base =
          tailCloseModel pbytes n b :=
        tailCloseModel_fcSkipBlocks_eq pbytes n base hbase32
      left
      cases hmb0 : tailCloseModel pbytes n base with
      | some q =>
          have hmbB : tailCloseModel pbytes n b = some q := by
            rw [← hskipEq]; exact hmb0
          rw [hmbB] at hretMatch
          obtain ⟨st', hloopRet, hheap, hdef, hnext⟩ := hretMatch
          have hInnerStmtRet : runTask p o (fuel - 3)
              (.stmt st2 fcInnerWhile) =
              .ex (.returned (.ok tailCloseRetTy
                (.scalar (.int false 64 q))) st') := by
            rw [hwhileEq]
            simpa using hloopRet
          have hbody2Ret : runTask p o (fuel - 2) (.stmt st2 body2) =
              .ex (.returned (.ok tailCloseRetTy
                (.scalar (.int false 64 q))) st') :=
            sc_stmt_seq_returned p o (fuel - 2) (by omega) st2
              fcInnerWhile (.seq s assignPosCtz fcSkip)
              (.ok tailCloseRetTy (.scalar (.int false 64 q))) st'
              hInnerStmtRet
          have hbody1Ret : runTask p o (fuel - 1) (.stmt st11 body1) =
              .ex (.returned (.ok tailCloseRetTy
                (.scalar (.int false 64 q))) st') := by
            have ha : runTask p o (fuel - 1 - 1)
                (.stmt st11 (assignMaskCall 11)) = .ex (.normal st2) := by
              rw [show fuel - 1 - 1 = fuel - 2 by omega]
              exact hassignMask
            have hb : runTask p o (fuel - 1 - 1) (.stmt st2 body2) =
                .ex (.returned (.ok tailCloseRetTy
                  (.scalar (.int false 64 q))) st') := by
              rw [show fuel - 1 - 1 = fuel - 2 by omega]
              exact hbody2Ret
            exact sc_stmt_seq p o (fuel - 1) (by omega) st11
              (assignMaskCall 11) body2 st2
              (.ex (.returned (.ok tailCloseRetTy
                (.scalar (.int false 64 q))) st')) ha hb
          have hdeclRet : runTask p o fuel (.stmt st fcDeclP) =
              .ex (.returned (.ok tailCloseRetTy
                (.scalar (.int false 64 q))) st') := by
            have hbody1Ret' : runTask p o (fuel - 1)
                (.stmt { st with env := ⟨11, vptr, .const⟩ :: st.env } body1) =
                .ex (.returned (.ok tailCloseRetTy
                  (.scalar (.int false 64 q))) st') := by
              rw [hst11]
              exact hbody1Ret
            have h := sc_stmt_decl p o fuel (by omega) st .const 11 docTy
              ptrAddrExpr body1 vptr st
              (.ex (.returned (.ok tailCloseRetTy
                (.scalar (.int false 64 q))) st')) hptrRun hbody1Ret'
            simpa [fcDeclP, body1, body2, fcInnerWhile] using h
          refine ⟨st', ?_, hheap, hdef, hnext⟩
          simpa [st] using hdeclRet
      | none =>
          have hmbB : tailCloseModel pbytes n b = none := by
            rw [← hskipEq]; exact hmb0
          rw [hmbB] at hretMatch
          obtain ⟨st', hloopRet, hheap, hdef, hnext⟩ := hretMatch
          have hInnerStmtRet : runTask p o (fuel - 3)
              (.stmt st2 fcInnerWhile) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
            rw [hwhileEq]
            simpa using hloopRet
          have hbody2Ret : runTask p o (fuel - 2) (.stmt st2 body2) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') :=
            sc_stmt_seq_returned p o (fuel - 2) (by omega) st2
              fcInnerWhile (.seq s assignPosCtz fcSkip)
              (.err tailCloseRetTy refusedCode) st' hInnerStmtRet
          have hbody1Ret : runTask p o (fuel - 1) (.stmt st11 body1) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
            have ha : runTask p o (fuel - 1 - 1)
                (.stmt st11 (assignMaskCall 11)) = .ex (.normal st2) := by
              rw [show fuel - 1 - 1 = fuel - 2 by omega]
              exact hassignMask
            have hb : runTask p o (fuel - 1 - 1) (.stmt st2 body2) =
                .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
              rw [show fuel - 1 - 1 = fuel - 2 by omega]
              exact hbody2Ret
            exact sc_stmt_seq p o (fuel - 1) (by omega) st11
              (assignMaskCall 11) body2 st2
              (.ex (.returned (.err tailCloseRetTy refusedCode) st')) ha hb
          have hdeclRet : runTask p o fuel (.stmt st fcDeclP) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
            have hbody1Ret' : runTask p o (fuel - 1)
                (.stmt { st with env := ⟨11, vptr, .const⟩ :: st.env } body1) =
                .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
              rw [hst11]
              exact hbody1Ret
            have h := sc_stmt_decl p o fuel (by omega) st .const 11 docTy
              ptrAddrExpr body1 vptr st
              (.ex (.returned (.err tailCloseRetTy refusedCode) st'))
              hptrRun hbody1Ret'
            simpa [fcDeclP, body1, body2, fcInnerWhile] using h
          refine ⟨st', ?_, hheap, hdef, hnext⟩
          simpa [st] using hdeclRet

private theorem run_fcIteCondCont_true
    (p : Program) (o : ExternOracle)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hmasklt : mask < 2 ^ 32)
    (h10 : Env.lookup extra 10 = some ⟨10, .scalar (.bool true), .var⟩)
    (fuel : Nat) (hfuel : 101 ≤ fuel) :
    runTask p o fuel
      (.stmt (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)
        fcIteCondCont) =
      .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 base mask pos extra)) := by
  let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
  have h7st : Env.lookup st.env 7 = some ⟨7, maskVal mask, .var⟩ :=
    fcState_lookup7 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have h10st : Env.lookup st.env 10 = some ⟨10, .scalar (.bool true), .var⟩ := by
    simp [st, fcState, lookup_append, h10]
  have hcondEval : evalFCExpr p st condCont =
      some (.scalar (.bool ((!true) && decide (mask ≠ 0)))) :=
    evalFC_condCont p h7st h10st hmasklt
  have hcondFalse : runTask p o (fuel - 1) (.expr st condCont) =
      .ev (.ok (.scalar (.bool false)) st) := by
    have hrun := fc_run_expr p o (fuel - 1) st condCont
      (.scalar (.bool ((!true) && decide (mask ≠ 0)))) (by omega)
      (by fc_depth) hcondEval
    simpa using hrun
  have hskip : runTask p o (fuel - 1) (.stmt st fcSkip) = .ex (.normal st) := by
    simpa [fcSkip] using sc_stmt_skip p o (fuel - 1) (by omega) st
  have hite := sc_stmt_ite_false p o fuel (by omega) st condCont
    (.seq s assignPosCtz (.cont s)) fcSkip (.ex (.normal st))
    hcondFalse hskip
  simpa [st, fcIteCondCont] using hite

private theorem run_fcIteAdvance_true
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hbase64 : base < 2 ^ 64) (hbase_safe : base + 32 < 2 ^ 64)
    (h10 : Env.lookup extra 10 = some ⟨10, .scalar (.bool true), .var⟩)
    (fuel : Nat) (hfuel : 1500 + n ≤ fuel) :
    let st := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
    ((n < base + 32 ∧
      match tailCloseModel pbytes n base with
      | some q => ∃ st', runTask p o fuel (.stmt st fcIteAdvance) =
          .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
          st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0
      | none => ∃ st', runTask p o fuel (.stmt st fcIteAdvance) =
          .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
          st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0)
    ∨ (base + 32 ≤ n ∧
      runTask p o fuel (.stmt st fcIteAdvance) = .ex (.normal st))) := by
  let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
  have h10st : Env.lookup st.env 10 = some ⟨10, .scalar (.bool true), .var⟩ := by
    simp [st, fcState, lookup_append, h10]
  have hcondEval : evalFCExpr p st condAdvance =
      some (.scalar (.bool true)) := by
    simpa [condAdvance, advLocE] using
      evalFC_local p st 10 Ty.bool ⟨10, .scalar (.bool true), .var⟩ h10st
  have hcondTrue : runTask p o (fuel - 1) (.expr st condAdvance) =
      .ev (.ok (.scalar (.bool true)) st) :=
    fc_run_expr p o (fuel - 1) st condAdvance _ (by omega)
      (by fc_depth) hcondEval
  have hg := run_fcGuardStmt p o hlayout hfunc0 hfunc1 hglob pbytes n i0
    base0 mask0 pos0 base mask pos extra hextra hn hi0 hbase64 hbase_safe
    (fuel - 2) (by omega)
  rcases hg with hgT | hgF
  · obtain ⟨hlt, htail⟩ := hgT
    left
    refine ⟨hlt, ?_⟩
    cases hm : tailCloseModel pbytes n base with
    | some q =>
        rw [hm] at htail
        obtain ⟨st', hiteG, hheap, hdef, hnext⟩ := htail
        have hskip : runTask p o (fuel - 2) (.stmt st fcSkip) =
            .ex (.normal st) := by
          simpa [fcSkip] using sc_stmt_skip p o (fuel - 2) (by omega) st
        have hseq : runTask p o (fuel - 1)
            (.stmt st (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
            .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') := by
          have ha' : runTask p o (fuel - 1 - 1)
              (.stmt st (.ite s guardBase retTailStmt fcSkip)) =
              .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') := by
            rw [show fuel - 1 - 1 = fuel - 2 by omega]
            simpa [st] using hiteG
          exact sc_stmt_seq_returned p o (fuel - 1) (by omega) st
            (.ite s guardBase retTailStmt fcSkip) fcSkip _ st' ha'
        have hite := sc_stmt_ite_true p o fuel (by omega) st condAdvance
          (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)
          (.seq s assignBaseAdd32 (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))
          (.ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st'))
          hcondTrue hseq
        refine ⟨st', ?_, hheap, hdef, hnext⟩
        simpa [fcIteAdvance, st] using hite
    | none =>
        rw [hm] at htail
        obtain ⟨st', hiteG, hheap, hdef, hnext⟩ := htail
        have hseq : runTask p o (fuel - 1)
            (.stmt st (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
            .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
          have ha' : runTask p o (fuel - 1 - 1)
              (.stmt st (.ite s guardBase retTailStmt fcSkip)) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
            rw [show fuel - 1 - 1 = fuel - 2 by omega]
            simpa [st] using hiteG
          exact sc_stmt_seq_returned p o (fuel - 1) (by omega) st
            (.ite s guardBase retTailStmt fcSkip) fcSkip _ st' ha'
        have hite := sc_stmt_ite_true p o fuel (by omega) st condAdvance
          (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)
          (.seq s assignBaseAdd32 (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))
          (.ex (.returned (.err tailCloseRetTy refusedCode) st'))
          hcondTrue hseq
        refine ⟨st', ?_, hheap, hdef, hnext⟩
        simpa [fcIteAdvance, st] using hite
  · obtain ⟨hge, hiteG⟩ := hgF
    right
    refine ⟨hge, ?_⟩
    have hskip : runTask p o (fuel - 2) (.stmt st fcSkip) = .ex (.normal st) := by
      simpa [fcSkip] using sc_stmt_skip p o (fuel - 2) (by omega) st
    have hseq : runTask p o (fuel - 1)
        (.stmt st (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)) =
        .ex (.normal st) := by
      have ha' : runTask p o (fuel - 1 - 1)
          (.stmt st (.ite s guardBase retTailStmt fcSkip)) = .ex (.normal st) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        simpa [st] using hiteG
      exact sc_stmt_seq p o (fuel - 1) (by omega) st
        (.ite s guardBase retTailStmt fcSkip) fcSkip st (.ex (.normal st))
        ha' (by rw [show fuel - 1 - 1 = fuel - 2 by omega]; exact hskip)
    have hite := sc_stmt_ite_true p o fuel (by omega) st condAdvance
      (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip)
      (.seq s assignBaseAdd32 (.seq s (.ite s guardBase retTailStmt fcSkip) fcSkip))
      (.ex (.normal st)) hcondTrue hseq
    simpa [fcIteAdvance, st] using hite

private theorem run_fcAdvanceDeclP
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hfunc2 : p.func? 2 = some specialMaskId2Func)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hbase32 : base + 32 ≤ n) (hpos_lt_block : pos < base + 32)
    (h10 : Env.lookup extra 10 = some ⟨10, .scalar (.bool false), .var⟩)
    (htail : tailCloseModel pbytes n pos =
      tailCloseModel pbytes n (base + 32))
    (fuel : Nat) (hfuel : 3000 + n + (n - base) ≤ fuel) :
    let st := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
    (match tailCloseModel pbytes n pos with
     | some q => ∃ st', runTask p o fuel
          (.stmt st (.seq s fcIteAdvance fcDeclP)) =
          .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
          st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0
     | none => ∃ st', runTask p o fuel
          (.stmt st (.seq s fcIteAdvance fcDeclP)) =
          .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
          st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0)
    ∨ (∃ base' mask' pos' extra',
          runTask p o fuel (.stmt st (.seq s fcIteAdvance fcDeclP)) =
            .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 base' mask' pos' extra')) ∧
          fcInv pbytes n base' mask' pos' ∧ fcExtraOk extra' ∧
          pos < pos' ∧
          tailCloseModel pbytes n pos' = tailCloseModel pbytes n pos) := by
  let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
  have hadv := run_fcIteAdvance p o hlayout hfunc0 hfunc1 hglob
    pbytes n i0 base0 mask0 pos0 base mask pos extra hextra hn hi0 hbase32
    false h10 (fuel - 1) (by omega)
  rcases hadv with h1 | h2 | h3 | h4
  · exact False.elim (by simpa using h1.1)
  · exact False.elim (by simpa using h2.1)
  · obtain ⟨_, hlt64, hret⟩ := h3
    have hB : tailCloseModel pbytes n (base + 32) =
        tailCloseModel pbytes n pos := htail.symm
    left
    cases hm : tailCloseModel pbytes n pos with
    | some q =>
        have hBq : tailCloseModel pbytes n (base + 32) = some q := by
          rw [hB, hm]
        have hret' := hret
        rw [hBq] at hret'
        obtain ⟨st', haRet, hheap, hdef, hnext⟩ := hret'
        have haRet' : runTask p o (fuel - 1) (.stmt st fcIteAdvance) =
            .ex (.returned (.ok tailCloseRetTy
              (.scalar (.int false 64 q))) st') := by
          simpa [st] using haRet
        have hseqRet : runTask p o fuel
            (.stmt st (.seq s fcIteAdvance fcDeclP)) =
            .ex (.returned (.ok tailCloseRetTy
              (.scalar (.int false 64 q))) st') :=
          sc_stmt_seq_returned p o fuel (by omega) st fcIteAdvance fcDeclP
            (.ok tailCloseRetTy (.scalar (.int false 64 q))) st' haRet'
        refine ⟨st', ?_, hheap, hdef, hnext⟩
        simpa [st] using hseqRet
    | none =>
        have hBn : tailCloseModel pbytes n (base + 32) = none := by
          rw [hB, hm]
        have hret' := hret
        rw [hBn] at hret'
        obtain ⟨st', haRet, hheap, hdef, hnext⟩ := hret'
        have haRet' : runTask p o (fuel - 1) (.stmt st fcIteAdvance) =
            .ex (.returned (.err tailCloseRetTy refusedCode) st') := by
          simpa [st] using haRet
        have hseqRet : runTask p o fuel
            (.stmt st (.seq s fcIteAdvance fcDeclP)) =
            .ex (.returned (.err tailCloseRetTy refusedCode) st') :=
          sc_stmt_seq_returned p o fuel (by omega) st fcIteAdvance fcDeclP
            (.err tailCloseRetTy refusedCode) st' haRet'
        refine ⟨st', ?_, hheap, hdef, hnext⟩
        simpa [st] using hseqRet
  · obtain ⟨_, hge64, hnorm⟩ := h4
    let baseB : Nat := base + 32
    let stB : State := fcState pbytes n i0 base0 mask0 pos0 baseB mask pos extra
    have hnormB : runTask p o (fuel - 1) (.stmt st fcIteAdvance) =
        .ex (.normal stB) := by
      simpa [st, baseB, stB] using hnorm
    have hdecl := run_fcDeclP p o hlayout hfunc0 hfunc1 hfunc2 hglob
      pbytes n i0 base0 mask0 pos0 baseB mask pos extra hextra hn hi0
      (by omega) (fuel - 1) (by omega)
    have hB : tailCloseModel pbytes n baseB =
        tailCloseModel pbytes n pos := htail.symm
    cases hdm : tailCloseModel pbytes n baseB with
    | some q =>
        rw [hdm] at hdecl
        rcases hdecl with ⟨st', hdeclRet, hheap, hdef, hnext⟩ | hnormCont
        · have hq : tailCloseModel pbytes n pos = some q := by
            rw [← hB]; exact hdm
          have hseqRet : runTask p o fuel
              (.stmt st (.seq s fcIteAdvance fcDeclP)) =
              .ex (.returned (.ok tailCloseRetTy
                (.scalar (.int false 64 q))) st') :=
            sc_stmt_seq p o fuel (by omega) st fcIteAdvance fcDeclP stB
              (.ex (.returned (.ok tailCloseRetTy
                (.scalar (.int false 64 q))) st'))
              hnormB hdeclRet
          left
          rw [hq]
          refine ⟨st', hseqRet, hheap, hdef, hnext⟩
        · obtain ⟨b', m', p', e', hnormP, hinvP, hextraP, hle, htailP⟩ := hnormCont
          have hseqNorm : runTask p o fuel
              (.stmt st (.seq s fcIteAdvance fcDeclP)) =
              .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 b' m' p' e')) :=
            sc_stmt_seq p o fuel (by omega) st fcIteAdvance fcDeclP stB
              (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 b' m' p' e')))
              hnormB hnormP
          have hposlt : pos < p' := by
            have hbasele := fcInv_base_le hinvP
            dsimp [baseB] at hle
            omega
          have htailEq : tailCloseModel pbytes n p' =
              tailCloseModel pbytes n pos := by
            have hposModel : tailCloseModel pbytes n pos = some q := by
              rw [← hB]; exact hdm
            calc
              tailCloseModel pbytes n p' = some q := htailP.symm
              _ = tailCloseModel pbytes n pos := hposModel.symm
          right
          refine ⟨b', m', p', e', hseqNorm, hinvP, hextraP, hposlt, htailEq⟩
    | none =>
        rw [hdm] at hdecl
        rcases hdecl with ⟨st', hdeclRet, hheap, hdef, hnext⟩ | hnormCont
        · have hq : tailCloseModel pbytes n pos = none := by
            rw [← hB]; exact hdm
          have hseqRet : runTask p o fuel
              (.stmt st (.seq s fcIteAdvance fcDeclP)) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') :=
            sc_stmt_seq p o fuel (by omega) st fcIteAdvance fcDeclP stB
              (.ex (.returned (.err tailCloseRetTy refusedCode) st'))
              hnormB hdeclRet
          left
          rw [hq]
          refine ⟨st', hseqRet, hheap, hdef, hnext⟩
        · obtain ⟨b', m', p', e', hnormP, hinvP, hextraP, hle, htailP⟩ := hnormCont
          have hseqNorm : runTask p o fuel
              (.stmt st (.seq s fcIteAdvance fcDeclP)) =
              .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 b' m' p' e')) :=
            sc_stmt_seq p o fuel (by omega) st fcIteAdvance fcDeclP stB
              (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 b' m' p' e')))
              hnormB hnormP
          have hposlt : pos < p' := by
            have hbasele := fcInv_base_le hinvP
            dsimp [baseB] at hle
            omega
          have htailEq : tailCloseModel pbytes n p' =
              tailCloseModel pbytes n pos := by
            have hposModel : tailCloseModel pbytes n pos = none := by
              rw [← hB]; exact hdm
            calc
              tailCloseModel pbytes n p' = none := htailP.symm
              _ = tailCloseModel pbytes n pos := hposModel.symm
          right
          refine ⟨b', m', p', e', hseqNorm, hinvP, hextraP, hposlt, htailEq⟩

private theorem run_fcOuterBody
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hfunc2 : p.func? 2 = some specialMaskId2Func)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hinv : fcInv pbytes n base mask pos)
    (fuel : Nat) (hfuel : 4000 + 2 * n + (n - pos) ≤ fuel) :
    let st := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
    (((pbytes pos).toNat = 34 ∧
      ∃ st', runTask p o fuel (.stmt st fcWhileBody) =
        .ex (.returned (.scalar (.int false 64 pos)) st') ∧
        st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0)
    ∨ (match tailCloseModel pbytes n pos with
       | some q => ∃ st', runTask p o fuel (.stmt st fcWhileBody) =
            .ex (.returned (.ok tailCloseRetTy (.scalar (.int false 64 q))) st') ∧
            st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0
       | none => ∃ st', runTask p o fuel (.stmt st fcWhileBody) =
            .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
            st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0)
    ∨ (∃ base' mask' pos' extra',
          pos < pos' ∧ fcInv pbytes n base' mask' pos' ∧ fcExtraOk extra' ∧
          tailCloseModel pbytes n pos' = tailCloseModel pbytes n pos ∧
          (runTask p o fuel (.stmt st fcWhileBody) =
              .ex (.normal (fcState pbytes n i0 base0 mask0 pos0 base' mask' pos' extra')) ∨
            runTask p o fuel (.stmt st fcWhileBody) =
              .ex (.continued (fcState pbytes n i0 base0 mask0 pos0 base' mask' pos' extra'))))) := by
  let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
  have hinvKeep := hinv
  obtain ⟨hbase32, hmasklt, hmaskne, hbasele, hposin, hposctz, hmaskrepr⟩ := hinv
  have hposltn : pos < n := fcInv_pos_lt_n hinvKeep
  have hpos64 : pos < 2 ^ 64 := by omega
  have hbase64 : base < 2 ^ 64 := by omega
  have h4 := fcState_lookup4 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  have h8 := fcState_lookup8 pbytes n i0 base0 mask0 pos0 base mask pos extra hextra
  let c : Nat := (pbytes pos).toNat
  have hcEval : evalFCExpr p st cExpr = some (.scalar (.int false 8 c)) :=
    evalFC_cExpr p h4 h8 (by rfl) hpos64 hposltn
  have hcRun : runTask p o (fuel - 1) (.expr st cExpr) =
      .ev (.ok (.scalar (.int false 8 c)) st) :=
    fc_run_expr p o (fuel - 1) st cExpr _ (by omega) (by fc_depth) hcEval
  let extra9 : Env := ⟨9, .scalar (.int false 8 c), .const⟩ :: extra
  have hextra9 : fcExtraOk extra9 := fcExtraOk_cons hextra (by decide)
  let st9 : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra9
  have hst9 : { st with env := ⟨9, .scalar (.int false 8 c), .const⟩ :: st.env } = st9 := by
    simpa [st, st9, extra9] using
      fcState_push pbytes n i0 base0 mask0 pos0 base mask pos extra 9
        (.scalar (.int false 8 c)) .const
  have h9st9 : Env.lookup st9.env 9 = some ⟨9, .scalar (.int false 8 c), .const⟩ := by
    simp [st9, extra9, fcState, Env.lookup]
  have hcondQEval : evalFCExpr p st9 condQuote =
      some (.scalar (.bool (decide (c = 34)))) :=
    evalFC_condQuote p h9st9
  have hcondQRun : runTask p o (fuel - 3) (.expr st9 condQuote) =
      .ev (.ok (.scalar (.bool (decide (c = 34)))) st9) :=
    fc_run_expr p o (fuel - 3) st9 condQuote _ (by omega)
      (by fc_depth) hcondQEval
  by_cases hq : c = 34
  · left
    refine ⟨by simpa [c] using hq, ?_⟩
    have h8st9 := fcState_lookup8 pbytes n i0 base0 mask0 pos0 base mask pos extra9 hextra9
    have hposEval : evalFCExpr p st9 posLocE =
        some (.scalar (.int false 64 pos)) := evalFC_posLoc p h8st9
    have hposRun : runTask p o (fuel - 4) (.expr st9 posLocE) =
        .ev (.ok (.scalar (.int false 64 pos)) st9) :=
      fc_run_expr p o (fuel - 4) st9 posLocE _ (by omega)
        (by fc_depth) hposEval
    have hretStmt : runTask p o (fuel - 3) (.stmt st9 retPosStmt) =
        .ex (.returned (.scalar (.int false 64 pos)) st9) := by
      have h := sc_stmt_ret p o (fuel - 3) (by omega) st9 posLocE
        (.scalar (.int false 64 pos)) st9 hposRun
      simpa [retPosStmt] using h
    have hcondTrue : runTask p o (fuel - 3) (.expr st9 condQuote) =
        .ev (.ok (.scalar (.bool true)) st9) := by
      simpa [hq] using hcondQRun
    have hite : runTask p o (fuel - 2)
        (.stmt st9 (.ite s condQuote retPosStmt fcSkip)) =
        .ex (.returned (.scalar (.int false 64 pos)) st9) := by
      have h := sc_stmt_ite_true p o (fuel - 2) (by omega) st9 condQuote
        retPosStmt fcSkip (.ex (.returned (.scalar (.int false 64 pos)) st9))
        hcondTrue hretStmt
      simpa [s] using h
    have hbody : runTask p o (fuel - 1)
        (.stmt st9 (.seq s (.ite s condQuote retPosStmt fcSkip) fcDeclAdvance)) =
        .ex (.returned (.scalar (.int false 64 pos)) st9) :=
      sc_stmt_seq_returned p o (fuel - 1) (by omega) st9
        (.ite s condQuote retPosStmt fcSkip) fcDeclAdvance
        (.scalar (.int false 64 pos)) st9 hite
    have hbody' : runTask p o (fuel - 1)
        (.stmt { st with env := ⟨9, .scalar (.int false 8 c), .const⟩ :: st.env }
          (.seq s (.ite s condQuote retPosStmt fcSkip) fcDeclAdvance)) =
        .ex (.returned (.scalar (.int false 64 pos)) st9) := by
      rw [hst9]; exact hbody
    have hdecl := sc_stmt_decl p o fuel (by omega) st .const 9 Ty.u8 cExpr
      (.seq s (.ite s condQuote retPosStmt fcSkip) fcDeclAdvance)
      (.scalar (.int false 8 c)) st
      (.ex (.returned (.scalar (.int false 64 pos)) st9)) hcRun hbody'
    refine ⟨st9, ?_, ?_, ?_, ?_⟩
    · simpa [fcWhileBody] using hdecl
    · rfl
    · rfl
    · rfl
  · right
    have hdecFalse : decide (c = 34) = false := decide_eq_false hq
    have hcondQFalse : runTask p o (fuel - 3) (.expr st9 condQuote) =
        .ev (.ok (.scalar (.bool false)) st9) := by
      simpa [hdecFalse] using hcondQRun
    have hskip9 : runTask p o (fuel - 3) (.stmt st9 fcSkip) = .ex (.normal st9) := by
      simpa [fcSkip] using sc_stmt_skip p o (fuel - 3) (by omega) st9
    have hquoteNorm : runTask p o (fuel - 2)
        (.stmt st9 (.ite s condQuote retPosStmt fcSkip)) = .ex (.normal st9) := by
      have h := sc_stmt_ite_false p o (fuel - 2) (by omega) st9 condQuote
        retPosStmt fcSkip (.ex (.normal st9)) hcondQFalse hskip9
      simpa [s] using h
    have hboolEval : evalFCExpr p st9 (.boolLit s false) =
        some (.scalar (.bool false)) := evalFC_boolLit p st9 false
    have hboolRun : runTask p o (fuel - 3) (.expr st9 (.boolLit s false)) =
        .ev (.ok (.scalar (.bool false)) st9) :=
      fc_run_expr p o (fuel - 3) st9 (.boolLit s false)
        (.scalar (.bool false)) (by omega) (by simp [fcExprDepth]) hboolEval
    let extra10 : Env := ⟨10, .scalar (.bool false), .var⟩ :: extra9
    have hextra10 : fcExtraOk extra10 := fcExtraOk_cons hextra9 (by decide)
    let st10 : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra10
    have hst10 : { st9 with env := ⟨10, .scalar (.bool false), .var⟩ :: st9.env } = st10 := by
      simpa [st9, st10, extra10] using
        fcState_push pbytes n i0 base0 mask0 pos0 base mask pos extra9 10
          (.scalar (.bool false)) .var
    have h10_10 : Env.lookup extra10 10 =
        some ⟨10, .scalar (.bool false), .var⟩ := by
      simp [extra10, Env.lookup]
    have h9_10 : Env.lookup extra10 9 =
        some ⟨9, .scalar (.int false 8 c), .const⟩ := by
      simp [extra10, extra9, Env.lookup]
    have finish : ∀ (r : TaskRes),
        runTask p o (fuel - 3)
          (.stmt st10 (.seq s fcIteBackslash fcAfterBackslash)) = r →
        runTask p o fuel (.stmt st fcWhileBody) = r := by
      intro r hr
      have hdecl10 : runTask p o (fuel - 2) (.stmt st9 fcDeclAdvance) = r := by
        have hbody : runTask p o (fuel - 3)
            (.stmt { st9 with env := ⟨10, .scalar (.bool false), .var⟩ :: st9.env }
              (.seq s fcIteBackslash fcAfterBackslash)) = r := by
          rw [hst10]; exact hr
        have h := sc_stmt_decl p o (fuel - 2) (by omega) st9 .var 10 Ty.bool
          (.boolLit s false) (.seq s fcIteBackslash fcAfterBackslash)
          (.scalar (.bool false)) st9 r hboolRun hbody
        simpa [fcDeclAdvance] using h
      have hbodyAfter : runTask p o (fuel - 1)
          (.stmt st9 (.seq s (.ite s condQuote retPosStmt fcSkip) fcDeclAdvance)) = r := by
        have ha : runTask p o (fuel - 1 - 1)
            (.stmt st9 (.ite s condQuote retPosStmt fcSkip)) = .ex (.normal st9) := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]; exact hquoteNorm
        have hb : runTask p o (fuel - 1 - 1) (.stmt st9 fcDeclAdvance) = r := by
          rw [show fuel - 1 - 1 = fuel - 2 by omega]; exact hdecl10
        exact sc_stmt_seq p o (fuel - 1) (by omega) st9
          (.ite s condQuote retPosStmt fcSkip) fcDeclAdvance st9 r ha hb
      have hbody : runTask p o (fuel - 1)
          (.stmt { st with env := ⟨9, .scalar (.int false 8 c), .const⟩ :: st.env }
            (.seq s (.ite s condQuote retPosStmt fcSkip) fcDeclAdvance)) = r := by
        rw [hst9]; exact hbodyAfter
      have hdecl9 := sc_stmt_decl p o fuel (by omega) st .const 9 Ty.u8 cExpr
        (.seq s (.ite s condQuote retPosStmt fcSkip) fcDeclAdvance)
        (.scalar (.int false 8 c)) st r hcRun hbody
      simpa [fcWhileBody] using hdecl9
    have seqBack : ∀ (stA : State) (r : TaskRes),
        runTask p o (fuel - 4) (.stmt st10 fcIteBackslash) = .ex (.normal stA) →
        runTask p o (fuel - 4) (.stmt stA fcAfterBackslash) = r →
        runTask p o (fuel - 3)
          (.stmt st10 (.seq s fcIteBackslash fcAfterBackslash)) = r := by
      intro stA r hb ha
      exact sc_stmt_seq p o (fuel - 3) (by omega) st10 fcIteBackslash
        fcAfterBackslash stA r hb ha
    have seqAfter : ∀ (stA : State) (r : TaskRes),
        runTask p o (fuel - 5) (.stmt stA fcIteCondCont) = .ex (.normal stA) →
        runTask p o (fuel - 5) (.stmt stA (.seq s fcIteAdvance fcDeclP)) = r →
        runTask p o (fuel - 4) (.stmt stA fcAfterBackslash) = r := by
      intro stA r hc hb
      exact sc_stmt_seq p o (fuel - 4) (by omega) stA fcIteCondCont
        (.seq s fcIteAdvance fcDeclP) stA r hc hb
    have seqAfterCont : ∀ (stA stC : State),
        runTask p o (fuel - 5) (.stmt stA fcIteCondCont) = .ex (.continued stC) →
        runTask p o (fuel - 4) (.stmt stA fcAfterBackslash) = .ex (.continued stC) := by
      intro stA stC hc
      exact sc_stmt_seq_continued p o (fuel - 4) (by omega) stA fcIteCondCont
        (.seq s fcIteAdvance fcDeclP) stC hc
    have finishAfter : ∀ (stA : State) (r : TaskRes),
        runTask p o (fuel - 4) (.stmt st10 fcIteBackslash) = .ex (.normal stA) →
        runTask p o (fuel - 4) (.stmt stA fcAfterBackslash) = r →
        runTask p o fuel (.stmt st fcWhileBody) = r := by
      intro stA r hb ha
      exact finish r (seqBack stA r hb ha)
    have hback := run_fcBackslashBranch p o pbytes n i0 base0 mask0 pos0
      base mask pos c extra10 hextra10 h9_10 h10_10 hn hinvKeep (fuel - 4) (by omega)
    rcases hback with hA | hB | hC
    · -- non-backslash special byte
      rcases hA with ⟨hcNot92, hbackA⟩
      let maskA : Nat := mask &&& (mask - 1)
      let stA : State := fcState pbytes n i0 base0 mask0 pos0 base maskA pos extra10
      have hbackA' : runTask p o (fuel - 4) (.stmt st10 fcIteBackslash) =
          .ex (.normal stA) := by
        simpa [st10, stA, maskA] using hbackA
      let off : Nat := pos - base
      have hoff_eq : off = ctzNatAux mask 32 := fcInv_off_eq hinvKeep
      have hoff_lt : off < 32 := by
        have := fcInv_off_lt hinvKeep
        simpa [off, fcInv_off_eq hinvKeep] using this
      have hbits := fcInv_ctz_bit hinvKeep
      have hbit_off : mask.testBit off = true := by
        rw [hoff_eq]; exact hbits.1
      have hlow_off : ∀ k, k < off → mask.testBit k = false := by
        intro k hk
        rw [hoff_eq] at hk
        exact hbits.2 k hk
      have hblock : mask = fcBlockMask pbytes base &&& fcKeepFrom off := by
        simpa [off] using hmaskrepr
      have hmaskAeq : maskA =
          fcBlockMask pbytes base &&& fcKeepFrom (off + 1) :=
        fcMask_clear_control (fcBlockMask pbytes base) mask off hmasklt
          hbit_off hlow_off hblock hoff_lt
      have hmaskltA : maskA < 2 ^ 32 := by
        have hlt1 : (mask - 1) < 2 ^ 32 := by omega
        simpa [maskA] using Nat.and_lt_two_pow mask (y := mask - 1) (n := 32) hlt1
      have hcondA := run_fcIteCondCont p o pbytes n i0 base0 mask0 pos0
        base maskA pos extra10 hextra10 hn hbase32 hmaskltA h10_10
        (fuel - 5) (by omega)
      rcases hcondA with ⟨hdecA, hcontA⟩ | ⟨hmaskA0, hcontNormA⟩
      · have hneA : maskA ≠ 0 := of_decide_eq_true hdecA
        let posA : Nat := base + ctzNatAux maskA 32
        let stAC : State := fcState pbytes n i0 base0 mask0 pos0 base maskA posA extra10
        have hcontA' : runTask p o (fuel - 5) (.stmt stA fcIteCondCont) =
            .ex (.continued stAC) := by
          simpa [stA, posA, stAC] using hcontA
        have hinvA : fcInv pbytes n base maskA posA := by
          have h := fcInv_after_mask pbytes n base (off + 1) maskA hbase32
            (by omega) hmaskAeq hneA
          simpa [posA] using h
        have hposAl : pos < posA := by
          have hle := le_ctz_of_mask_eq (fcBlockMask pbytes base) maskA (off + 1)
            hmaskltA hmaskAeq hneA (by omega)
          dsimp [posA, off] at *
          omega
        have htailA : tailCloseModel pbytes n posA =
            tailCloseModel pbytes n pos := by
          have hq22 : pbytes pos ≠ 0x22 := by
            intro h; apply hq; simpa [c, h]
          have hq5c : pbytes pos ≠ 0x5C := by
            intro h; apply hcNot92; simpa [c, h]
          have hother := tailCloseModel_other pbytes n pos hposltn hq22 hq5c
          have hskip := tailCloseModel_skip_to_ctz pbytes n base (off + 1)
            maskA hbase32 (by omega) hmaskAeq hmaskltA hneA
          have hpos1 : base + (off + 1) = pos + 1 := by dsimp [off]; omega
          rw [hpos1] at hskip
          exact hskip.symm.trans hother.symm
        have hAfter := seqAfterCont stA stAC hcontA'
        have hfinal := finishAfter stA (.ex (.continued stAC)) hbackA' hAfter
        right
        refine ⟨base, maskA, posA, extra10, hposAl, hinvA, hextra10, htailA, ?_⟩
        exact Or.inr hfinal
      · have hzeroBlock : fcBlockMask pbytes base &&& fcKeepFrom (off + 1) = 0 := by
          rw [← hmaskAeq]; exact hmaskA0
        have hq22 : pbytes pos ≠ 0x22 := by
          intro h; apply hq; simpa [c, h]
        have hq5c : pbytes pos ≠ 0x5C := by
          intro h; apply hcNot92; simpa [c, h]
        have hother := tailCloseModel_other pbytes n pos hposltn hq22 hq5c
        have hskip := tailCloseModel_skip_zero_block pbytes n base (off + 1)
          hbase32 (by omega) hzeroBlock
        have hpos1 : base + (off + 1) = pos + 1 := by dsimp [off]; omega
        rw [hpos1] at hskip
        have htailBase : tailCloseModel pbytes n pos =
            tailCloseModel pbytes n (base + 32) := hother.trans hskip
        have hcontNormA' : runTask p o (fuel - 5) (.stmt stA fcIteCondCont) =
            .ex (.normal stA) := by
          simpa [stA] using hcontNormA
        have hAD := run_fcAdvanceDeclP p o hlayout hfunc0 hfunc1 hfunc2 hglob
          pbytes n i0 base0 mask0 pos0 base maskA pos extra10 hextra10
          hn hi0 hbase32 (fcInv_pos_in hinvKeep) h10_10 htailBase
          (fuel - 5) (by omega)
        rcases hAD with hADret | hADnorm
        · left
          cases hm : tailCloseModel pbytes n pos with
          | some q =>
              rw [hm] at hADret
              obtain ⟨st', hseqRet, hheap, hdef, hnext⟩ := hADret
              have hAfter := seqAfter stA
                (.ex (.returned (.ok tailCloseRetTy
                  (.scalar (.int false 64 q))) st'))
                hcontNormA' hseqRet
              have hfinal := finishAfter stA
                (.ex (.returned (.ok tailCloseRetTy
                  (.scalar (.int false 64 q))) st')) hbackA' hAfter
              refine ⟨st', ?_, hheap, hdef, hnext⟩
              simpa [st] using hfinal
          | none =>
              rw [hm] at hADret
              obtain ⟨st', hseqRet, hheap, hdef, hnext⟩ := hADret
              have hAfter := seqAfter stA
                (.ex (.returned (.err tailCloseRetTy refusedCode) st'))
                hcontNormA' hseqRet
              have hfinal := finishAfter stA
                (.ex (.returned (.err tailCloseRetTy refusedCode) st'))
                hbackA' hAfter
              refine ⟨st', ?_, hheap, hdef, hnext⟩
              simpa [st] using hfinal
        · obtain ⟨bN, mN, pN, eN, hseqNorm, hinvN, hextraN, hposlt, htailN⟩ := hADnorm
          have hAfter := seqAfter stA
            (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 bN mN pN eN)))
            hcontNormA' hseqNorm
          have hfinal := finishAfter stA
            (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 bN mN pN eN)))
            hbackA' hAfter
          right
          refine ⟨bN, mN, pN, eN, hposlt, hinvN, hextraN, htailN, ?_⟩
          exact Or.inl hfinal
    · -- backslash advancing past the block
      rcases hB with ⟨hc92, hgeB, extraB, hlook10B, hextraB, hbackB⟩
      let baseB : Nat := pos + 2
      let stB : State := fcState pbytes n i0 base0 mask0 pos0 baseB mask pos extraB
      have hbackB' : runTask p o (fuel - 4) (.stmt st10 fcIteBackslash) =
          .ex (.normal stB) := by
        simpa [st10, stB, baseB] using hbackB
      have hbase64B : baseB < 2 ^ 64 := by dsimp [baseB]; omega
      have hbase_safeB : baseB + 32 < 2 ^ 64 := by dsimp [baseB]; omega
      have hcondB := run_fcIteCondCont_true p o pbytes n i0 base0 mask0 pos0
        baseB mask pos extraB hextraB hmasklt hlook10B (fuel - 5) (by omega)
      have hextraSafeB : fcExtraOk extraB := hextraB
      have hlook10B' : Env.lookup extraB 10 =
          some ⟨10, .scalar (.bool true), .var⟩ := hlook10B
      have hbody3adv := run_fcIteAdvance_true p o hlayout hfunc0 hfunc1 hglob
        pbytes n i0 base0 mask0 pos0 baseB mask pos extraB hextraB hn hi0
        hbase64B hbase_safeB hlook10B' (fuel - 6) (by omega)
      have happlyRet : ∀ (r : TaskRes),
          runTask p o (fuel - 5)
            (.stmt stB (.seq s fcIteAdvance fcDeclP)) = r →
          runTask p o fuel (.stmt st fcWhileBody) = r := by
        intro r hr
        have hAfter := seqAfter stB r hcondB hr
        exact finishAfter stB r hbackB' hAfter
      have hposB : baseB = pos + 2 := rfl
      have hbyte5c : pbytes pos = 0x5C := by
        apply UInt8.toNat_inj.mp
        simpa [c] using hc92
      have hbackslashEq : tailCloseModel pbytes n pos =
          tailCloseModel pbytes n baseB := by
        have h := tailCloseModel_backslash pbytes n pos hposltn hbyte5c
        simpa [baseB] using h
      rcases hbody3adv with hBR | hBN
      · obtain ⟨hltB, hretB⟩ := hBR
        left
        cases hm : tailCloseModel pbytes n pos with
        | some q =>
            have hBq : tailCloseModel pbytes n baseB = some q := by
              rw [← hbackslashEq]; exact hm
            rw [hBq] at hretB
            obtain ⟨st', hretAdv, hheap, hdef, hnext⟩ := hretB
            have hseqRet : runTask p o (fuel - 5)
                (.stmt stB (.seq s fcIteAdvance fcDeclP)) =
                .ex (.returned (.ok tailCloseRetTy
                  (.scalar (.int false 64 q))) st') :=
              sc_stmt_seq_returned p o (fuel - 5) (by omega) stB
                fcIteAdvance fcDeclP
                (.ok tailCloseRetTy (.scalar (.int false 64 q))) st' hretAdv
            have hfinal := happlyRet
              (.ex (.returned (.ok tailCloseRetTy
                (.scalar (.int false 64 q))) st')) hseqRet
            refine ⟨st', ?_, hheap, hdef, hnext⟩
            simpa [st] using hfinal
        | none =>
            have hBn : tailCloseModel pbytes n baseB = none := by
              rw [← hbackslashEq]; exact hm
            rw [hBn] at hretB
            obtain ⟨st', hretAdv, hheap, hdef, hnext⟩ := hretB
            have hseqRet : runTask p o (fuel - 5)
                (.stmt stB (.seq s fcIteAdvance fcDeclP)) =
                .ex (.returned (.err tailCloseRetTy refusedCode) st') :=
              sc_stmt_seq_returned p o (fuel - 5) (by omega) stB
                fcIteAdvance fcDeclP
                (.err tailCloseRetTy refusedCode) st' hretAdv
            have hfinal := happlyRet
              (.ex (.returned (.err tailCloseRetTy refusedCode) st')) hseqRet
            refine ⟨st', ?_, hheap, hdef, hnext⟩
            simpa [st] using hfinal
      · obtain ⟨hgeB32, hnormB⟩ := hBN
        have hdeclB := run_fcDeclP p o hlayout hfunc0 hfunc1 hfunc2 hglob
          pbytes n i0 base0 mask0 pos0 baseB mask pos extraB hextraB hn hi0
          hgeB32 (fuel - 6) (by omega)
        have happly : ∀ (r : TaskRes),
            runTask p o (fuel - 6) (.stmt stB fcDeclP) = r →
            runTask p o fuel (.stmt st fcWhileBody) = r := by
          intro r hr
          have hseq := sc_stmt_seq p o (fuel - 5) (by omega) stB
            fcIteAdvance fcDeclP stB r hnormB hr
          exact happlyRet r hseq
        cases hdm : tailCloseModel pbytes n pos with
        | some q =>
            have hBq : tailCloseModel pbytes n baseB = some q := by
              rw [← hbackslashEq]; exact hdm
            rw [hBq] at hdeclB
            rcases hdeclB with ⟨st', hretD, hheap, hdef, hnext⟩ | hnormD
            · have hfinal := happly
                (.ex (.returned (.ok tailCloseRetTy
                  (.scalar (.int false 64 q))) st')) hretD
              left
              refine ⟨st', ?_, hheap, hdef, hnext⟩
              simpa [st] using hfinal
            · obtain ⟨bN, mN, pN, eN, hnormP, hinvN, hextraN, hle, htailP⟩ := hnormD
              have hposlt : pos < pN := by
                have hbl := fcInv_base_le hinvN
                dsimp [baseB] at hle
                omega
              have htailN : tailCloseModel pbytes n pN = some q := htailP.symm
              have hfinal := happly
                (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 bN mN pN eN)))
                hnormP
              right
              refine ⟨bN, mN, pN, eN, hposlt, hinvN, hextraN, htailN, ?_⟩
              exact Or.inl hfinal
        | none =>
            have hBn : tailCloseModel pbytes n baseB = none := by
              rw [← hbackslashEq]; exact hdm
            rw [hBn] at hdeclB
            rcases hdeclB with ⟨st', hretD, hheap, hdef, hnext⟩ | hnormD
            · have hfinal := happly
                (.ex (.returned (.err tailCloseRetTy refusedCode) st')) hretD
              left
              refine ⟨st', ?_, hheap, hdef, hnext⟩
              simpa [st] using hfinal
            · obtain ⟨bN, mN, pN, eN, hnormP, hinvN, hextraN, hle, htailP⟩ := hnormD
              have hposlt : pos < pN := by
                have hbl := fcInv_base_le hinvN
                dsimp [baseB] at hle
                omega
              have htailN : tailCloseModel pbytes n pN = none := htailP.symm
              have hfinal := happly
                (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 bN mN pN eN)))
                hnormP
              right
              refine ⟨bN, mN, pN, eN, hposlt, hinvN, hextraN, htailN, ?_⟩
              exact Or.inl hfinal
    · -- backslash inside the block
      rcases hC with ⟨hc92, hltC, hextraC, hbackC⟩
      let clear : Nat := pos + 2 - base
      let maskC : Nat := mask &&& fcKeepFrom clear
      let extraC : Env :=
        ⟨12, .scalar (.int false 5 clear), .const⟩ ::
          ⟨11, .scalar (.int false 64 (pos + 2)), .const⟩ :: extra10
      let stC : State := fcState pbytes n i0 base0 mask0 pos0 base maskC pos extraC
      have hbackC' : runTask p o (fuel - 4) (.stmt st10 fcIteBackslash) =
          .ex (.normal stC) := by
        simpa [st10, stC, maskC, extraC, clear] using hbackC
      have hclear_lt : clear < 32 := by dsimp [clear]; omega
      have hclear_le : clear ≤ 32 := by omega
      have hoff_eq : pos - base = ctzNatAux mask 32 := fcInv_off_eq hinvKeep
      have hblock : mask = fcBlockMask pbytes base &&& fcKeepFrom (pos - base) :=
        hmaskrepr
      have hmaskCeq : maskC =
          fcBlockMask pbytes base &&& fcKeepFrom clear := by
        have h := fcMask_clear_escape (fcBlockMask pbytes base) mask
          (pos - base) clear hblock (by dsimp [clear]; omega) hclear_le
        simpa [maskC] using h
      have hmaskltC : maskC < 2 ^ 32 := by
        have hlt1 := fcKeepFrom_lt clear hclear_le
        simpa [maskC] using Nat.and_lt_two_pow mask (y := fcKeepFrom clear) (n := 32) hlt1
      have h10C : Env.lookup extraC 10 =
          some ⟨10, .scalar (.bool false), .var⟩ := by
        simp [extraC, extra10, Env.lookup]
      have hcondC := run_fcIteCondCont p o pbytes n i0 base0 mask0 pos0
        base maskC pos extraC hextraC hn hbase32 hmaskltC h10C
        (fuel - 5) (by omega)
      have hbyte5c : pbytes pos = 0x5C := by
        apply UInt8.toNat_inj.mp
        simpa [c] using hc92
      have hbaseClear : base + clear = pos + 2 := by dsimp [clear]; omega
      rcases hcondC with ⟨hdecC, hcontC⟩ | ⟨hmaskC0, hcontNormC⟩
      · have hneC : maskC ≠ 0 := of_decide_eq_true hdecC
        let posC : Nat := base + ctzNatAux maskC 32
        let stCC : State := fcState pbytes n i0 base0 mask0 pos0 base maskC posC extraC
        have hcontC' : runTask p o (fuel - 5) (.stmt stC fcIteCondCont) =
            .ex (.continued stCC) := by
          simpa [stC, posC, stCC] using hcontC
        have hinvC : fcInv pbytes n base maskC posC := by
          have h := fcInv_after_mask pbytes n base clear maskC hbase32
            hclear_le hmaskCeq hneC
          simpa [posC] using h
        have hposCl : pos < posC := by
          have hle := le_ctz_of_mask_eq (fcBlockMask pbytes base) maskC clear
            hmaskltC hmaskCeq hneC hclear_le
          dsimp [posC, clear] at *
          omega
        have htailC : tailCloseModel pbytes n posC =
            tailCloseModel pbytes n pos := by
          have hbackEq := tailCloseModel_backslash pbytes n pos hposltn hbyte5c
          have hskip := tailCloseModel_skip_to_ctz pbytes n base clear maskC
            hbase32 hclear_le hmaskCeq hmaskltC hneC
          have hstep : tailCloseModel pbytes n (pos + 2) =
              tailCloseModel pbytes n (base + clear) := by rw [hbaseClear]
          calc
            tailCloseModel pbytes n posC = tailCloseModel pbytes n (base + clear) :=
              hskip.symm
            _ = tailCloseModel pbytes n (pos + 2) := hstep.symm
            _ = tailCloseModel pbytes n pos := hbackEq.symm
        have hAfter := seqAfterCont stC stCC hcontC'
        have hfinal := finishAfter stC (.ex (.continued stCC)) hbackC' hAfter
        right
        refine ⟨base, maskC, posC, extraC, hposCl, hinvC, hextraC, htailC, ?_⟩
        exact Or.inr hfinal
      · have hzeroBlock : fcBlockMask pbytes base &&& fcKeepFrom clear = 0 := by
          rw [← hmaskCeq]; exact hmaskC0
        have hbackEq := tailCloseModel_backslash pbytes n pos hposltn hbyte5c
        have hskip := tailCloseModel_skip_zero_block pbytes n base clear
          hbase32 hclear_le hzeroBlock
        have hstep : tailCloseModel pbytes n (pos + 2) =
            tailCloseModel pbytes n (base + clear) := by rw [hbaseClear]
        have htailBase : tailCloseModel pbytes n pos =
            tailCloseModel pbytes n (base + 32) := by
          calc
            tailCloseModel pbytes n pos = tailCloseModel pbytes n (pos + 2) := hbackEq
            _ = tailCloseModel pbytes n (base + clear) := hstep
            _ = tailCloseModel pbytes n (base + 32) := hskip
        have hcontNormC' : runTask p o (fuel - 5) (.stmt stC fcIteCondCont) =
            .ex (.normal stC) := by
          simpa [stC] using hcontNormC
        have hAD := run_fcAdvanceDeclP p o hlayout hfunc0 hfunc1 hfunc2 hglob
          pbytes n i0 base0 mask0 pos0 base maskC pos extraC hextraC
          hn hi0 hbase32 (fcInv_pos_in hinvKeep) h10C htailBase
          (fuel - 5) (by omega)
        rcases hAD with hADret | hADnorm
        · left
          cases hm : tailCloseModel pbytes n pos with
          | some q =>
              rw [hm] at hADret
              obtain ⟨st', hseqRet, hheap, hdef, hnext⟩ := hADret
              have hAfter := seqAfter stC
                (.ex (.returned (.ok tailCloseRetTy
                  (.scalar (.int false 64 q))) st'))
                hcontNormC' hseqRet
              have hfinal := finishAfter stC
                (.ex (.returned (.ok tailCloseRetTy
                  (.scalar (.int false 64 q))) st'))
                hbackC' hAfter
              refine ⟨st', ?_, hheap, hdef, hnext⟩
              simpa [st] using hfinal
          | none =>
              rw [hm] at hADret
              obtain ⟨st', hseqRet, hheap, hdef, hnext⟩ := hADret
              have hAfter := seqAfter stC
                (.ex (.returned (.err tailCloseRetTy refusedCode) st'))
                hcontNormC' hseqRet
              have hfinal := finishAfter stC
                (.ex (.returned (.err tailCloseRetTy refusedCode) st'))
                hbackC' hAfter
              refine ⟨st', ?_, hheap, hdef, hnext⟩
              simpa [st] using hfinal
        · obtain ⟨bN, mN, pN, eN, hseqNorm, hinvN, hextraN, hposlt, htailN⟩ := hADnorm
          have hAfter := seqAfter stC
            (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 bN mN pN eN)))
            hcontNormC' hseqNorm
          have hfinal := finishAfter stC
            (.ex (.normal (fcState pbytes n i0 base0 mask0 pos0 bN mN pN eN)))
            hbackC' hAfter
          right
          refine ⟨bN, mN, pN, eN, hposlt, hinvN, hextraN, htailN, ?_⟩
          exact Or.inl hfinal

private theorem run_fcOuterWhile
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hfunc2 : p.func? 2 = some specialMaskId2Func)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 base mask pos : Nat)
    (extra : Env) (hextra : fcExtraOk extra)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hinv : fcInv pbytes n base mask pos)
    (fuel : Nat) (hfuel : 4100 + 2 * n + (n - pos) ≤ fuel) :
    let st := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
    match tailCloseModel pbytes n pos with
    | some q =>
        ∃ v st', runTask p o fuel
            (.loop st (.boolLit s true) none fcWhileBody) =
            .ex (.returned v st') ∧
          (v = .ok tailCloseRetTy (.scalar (.int false 64 q)) ∨
            v = .scalar (.int false 64 q)) ∧
          st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0
    | none =>
        ∃ st', runTask p o fuel
            (.loop st (.boolLit s true) none fcWhileBody) =
            .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
          st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧ st'.nextAlloc = 0 := by
  have aux : ∀ f : Nat, ∀ (base mask pos : Nat) (extra : Env),
      fcExtraOk extra → fcInv pbytes n base mask pos →
      4100 + 2 * n + (n - pos) ≤ f →
      let st := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
      match tailCloseModel pbytes n pos with
      | some q =>
          ∃ v st', runTask p o f
              (.loop st (.boolLit s true) none fcWhileBody) =
              .ex (.returned v st') ∧
            (v = .ok tailCloseRetTy (.scalar (.int false 64 q)) ∨
              v = .scalar (.int false 64 q)) ∧
            st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧
            st'.nextAlloc = 0
      | none =>
          ∃ st', runTask p o f
              (.loop st (.boolLit s true) none fcWhileBody) =
              .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
            st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧
            st'.nextAlloc = 0 := by
    intro f
    refine Nat.strongRecOn f (fun f ih => ?_)
    intro base mask pos extra hextra hinv hf
    let st : State := fcState pbytes n i0 base0 mask0 pos0 base mask pos extra
    have hposltn : pos < n := fcInv_pos_lt_n hinv
    have hcondExpr : evalFCExpr p st (.boolLit s true) =
        some (.scalar (.bool true)) := evalFC_boolLit p st true
    have hcondRun : runTask p o (f - 1) (.expr st (.boolLit s true)) =
        .ev (.ok (.scalar (.bool true)) st) :=
      fc_run_expr p o (f - 1) st (.boolLit s true)
        (.scalar (.bool true)) (by omega) (by simp [fcExprDepth]) hcondExpr
    have hbody := run_fcOuterBody p o hlayout hfunc0 hfunc1 hfunc2 hglob
      pbytes n i0 base0 mask0 pos0 base mask pos extra hextra hn hi0 hinv
      (f - 1) (by omega)
    rcases hbody with hq | hret | hcont
    · obtain ⟨hbyteNat, st', hr, hheap, hdef, hnext⟩ := hq
      have hbyte : pbytes pos = 0x22 := by
        apply UInt8.toNat_inj.mp
        simpa using hbyteNat
      have hmodel : tailCloseModel pbytes n pos = some pos :=
        tailCloseModel_quote pbytes n pos hposltn hbyte
      have hloop := sc_loop_returned p o f (by omega) st st'
        (.boolLit s true) fcWhileBody (.scalar (.int false 64 pos))
        hcondRun hr
      rw [hmodel]
      refine ⟨.scalar (.int false 64 pos), st', ?_, Or.inr rfl, hheap, hdef, hnext⟩
      simpa [st] using hloop
    · cases hm : tailCloseModel pbytes n pos with
      | some q =>
          rw [hm] at hret
          obtain ⟨st', hr, hheap, hdef, hnext⟩ := hret
          have hloop := sc_loop_returned p o f (by omega) st st'
            (.boolLit s true) fcWhileBody
            (.ok tailCloseRetTy (.scalar (.int false 64 q))) hcondRun hr
          refine ⟨.ok tailCloseRetTy (.scalar (.int false 64 q)), st', ?_,
            Or.inl rfl, hheap, hdef, hnext⟩
          simpa [st] using hloop
      | none =>
          rw [hm] at hret
          obtain ⟨st', hr, hheap, hdef, hnext⟩ := hret
          have hloop := sc_loop_returned p o f (by omega) st st'
            (.boolLit s true) fcWhileBody
            (.err tailCloseRetTy refusedCode) hcondRun hr
          refine ⟨st', ?_, hheap, hdef, hnext⟩
          simpa [st] using hloop
    · obtain ⟨base', mask', pos', extra', hposlt, hinv', hextra', htailEq, hrun⟩ := hcont
      let st' : State := fcState pbytes n i0 base0 mask0 pos0 base' mask' pos' extra'
      have hrec := ih (f - 1) (by omega) base' mask' pos' extra' hextra' hinv'
        (by omega)
      have hrec' := hrec
      rw [htailEq] at hrec'
      have hloopEq : runTask p o f
          (.loop st (.boolLit s true) none fcWhileBody) =
          runTask p o (f - 1)
            (.loop st' (.boolLit s true) none fcWhileBody) := by
        rcases hrun with hnorm | hcontBody
        · exact sc_loop_normal p o f (by omega) st st' (.boolLit s true)
            fcWhileBody hcondRun hnorm
        · exact sc_loop_continued p o f (by omega) st st' (.boolLit s true)
            fcWhileBody hcondRun hcontBody
      dsimp only
      rw [hloopEq]
      exact hrec'
  exact aux fuel base mask pos extra hextra hinv hfuel

private theorem fcEval_docField_at (p : Program)
    (hlayout : p.layout = parserErrorLayout)
    (pbytes : Nat -> UInt8) (n i0 : Nat) (st : State)
    (hself : Env.lookup st.env 0 = some ⟨0, fcSelfVal, .const⟩)
    (hheap : st.heap = parserDocHeap pbytes n i0) :
    evalFCExpr p st docFieldExpr = some docVal := by
  simp only [evalFCExpr, docFieldExpr, s, hself]
  rw [hheap]
  simp [fcSelfVal, parserDocField_read p hlayout pbytes n i0]

private theorem fcEval_nField_at (p : Program)
    (hlayout : p.layout = parserErrorLayout)
    (pbytes : Nat -> UInt8) (n i0 : Nat) (st : State)
    (hself : Env.lookup st.env 0 = some ⟨0, fcSelfVal, .const⟩)
    (hheap : st.heap = parserDocHeap pbytes n i0) (hn : n < 2 ^ 64) :
    evalFCExpr p st nFieldExpr = some (nVal n) := by
  simp only [evalFCExpr, nFieldExpr, s, hself]
  rw [hheap]
  simp [fcSelfVal, parserNField_read p hlayout pbytes n i0 hn, nVal]

private theorem run_findCloseBody
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hfunc2 : p.func? 2 = some specialMaskId2Func)
    (hglob : p.globals = tailCloseGlobals)
    (f : Func) (hparams : f.params = findCloseFunc.params)
    (hbody : f.body = findCloseFunc.body)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 : Nat)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hb : base0 < 2 ^ 64) (hm : mask0 < 2 ^ 32) (hp : pos0 < 2 ^ 64)
    (hblock : base0 + 32 ≤ n)
    (hmask : mask0 = fcBlockMask pbytes base0)
    (hnonzero : mask0 ≠ 0)
    (hpos : pos0 = base0 + ctzNatAux mask0 32)
    (st0 : State)
    (henv : st0.env = Env.ofParams f.params
      [fcSelfVal, baseVal base0, maskVal mask0, posVal pos0])
    (hheap : st0.heap = parserDocHeap pbytes n i0)
    (hdef : st0.defers = [])
    (hnext : st0.nextAlloc = 0)
    (fuel : Nat) (hfuel : 4300 + 3 * n ≤ fuel) :
    match findCloseModel pbytes n base0 mask0 pos0 with
    | some q =>
        ∃ v st', runTask p o fuel (.stmt st0 f.body) =
            .ex (.returned v st') ∧
          (v = .ok tailCloseRetTy (.scalar (.int false 64 q)) ∨
            v = .scalar (.int false 64 q)) ∧
          st'.heap = parserDocHeap pbytes n i0 ∧ st'.defers = [] ∧
          st'.nextAlloc = 0
    | none =>
        ∃ st', runTask p o fuel (.stmt st0 f.body) =
            .ex (.returned (.err tailCloseRetTy refusedCode) st') ∧
          st'.heap = tailCloseFailHeap pbytes n i0 ∧ st'.defers = [] ∧
          st'.nextAlloc = 0 := by
  let e0 : Env := Env.ofParams f.params
    [fcSelfVal, baseVal base0, maskVal mask0, posVal pos0]
  have he0 : st0.env = e0 := henv
  have he0list : e0 =
      [⟨0, fcSelfVal, .const⟩,
       ⟨1, baseVal base0, .const⟩,
       ⟨2, maskVal mask0, .const⟩,
       ⟨3, posVal pos0, .const⟩] := by
    simp [e0, hparams, Env.ofParams, findCloseFunc]
  have hn64 : n < 2 ^ 64 := by omega
  let s4 : State := { st0 with env := ⟨4, docVal, .const⟩ :: st0.env }
  let s5 : State := { st0 with env := ⟨5, nVal n, .const⟩ :: s4.env }
  let s6 : State := { st0 with env := ⟨6, baseVal base0, .var⟩ :: s5.env }
  let s7 : State := { st0 with env := ⟨7, maskVal mask0, .var⟩ :: s6.env }
  let s8 : State := { st0 with env := ⟨8, posVal pos0, .var⟩ :: s7.env }
  have hs4 : s4.env = ⟨4, docVal, .const⟩ :: st0.env := rfl
  have hs5 : s5.env = ⟨5, nVal n, .const⟩ :: s4.env := rfl
  have hs6 : s6.env = ⟨6, baseVal base0, .var⟩ :: s5.env := rfl
  have hs7 : s7.env = ⟨7, maskVal mask0, .var⟩ :: s6.env := rfl
  have hs8 : s8.env = ⟨8, posVal pos0, .var⟩ :: s7.env := rfl
  have hs8fc : s8 = fcState pbytes n i0 base0 mask0 pos0
      base0 mask0 pos0 ([] : Env) := by
    simp [s8, s7, s6, s5, s4, he0, he0list, fcState, fcBaseEnv,
      hheap, hdef, hnext, fcSelfVal, fcBase0Val, fcMask0Val, fcPos0Val,
      baseVal, maskVal, posVal, nVal, initialState]
  have hself0 : Env.lookup st0.env 0 = some ⟨0, fcSelfVal, .const⟩ := by
    rw [he0, he0list]; simp [Env.lookup]
  have hdocEval := fcEval_docField_at p hlayout pbytes n i0 st0 hself0 hheap
  have hdocRun : runTask p o (fuel - 1) (.expr st0 docFieldExpr) =
      .ev (.ok docVal st0) :=
    fc_run_expr p o (fuel - 1) st0 docFieldExpr docVal (by omega)
      (by fc_depth) hdocEval
  have hself4 : Env.lookup s4.env 0 = some ⟨0, fcSelfVal, .const⟩ := by
    rw [hs4, he0, he0list]; simp [Env.lookup]
  have hnEval := fcEval_nField_at p hlayout pbytes n i0 s4 hself4
    (by simpa [s4] using hheap) hn64
  have hnRun : runTask p o (fuel - 2) (.expr s4 nFieldExpr) =
      .ev (.ok (nVal n) s4) :=
    fc_run_expr p o (fuel - 2) s4 nFieldExpr (nVal n) (by omega)
      (by fc_depth) hnEval
  have h1look : Env.lookup s5.env 1 =
      some ⟨1, baseVal base0, .const⟩ := by
    rw [hs5, hs4, he0, he0list]; simp [Env.lookup]
  have h1Eval : evalFCExpr p s5 (.local s 1 Ty.u64) =
      some (baseVal base0) :=
    evalFC_local p s5 1 Ty.u64 ⟨1, baseVal base0, .const⟩ h1look
  have h1Run : runTask p o (fuel - 3) (.expr s5 (.local s 1 Ty.u64)) =
      .ev (.ok (baseVal base0) s5) :=
    fc_run_expr p o (fuel - 3) s5 (.local s 1 Ty.u64) (baseVal base0)
      (by omega) (by fc_depth) h1Eval
  have h2look : Env.lookup s6.env 2 =
      some ⟨2, maskVal mask0, .const⟩ := by
    rw [hs6, hs5, hs4, he0, he0list]; simp [Env.lookup]
  have h2Eval : evalFCExpr p s6 (.local s 2 Ty.u32) =
      some (maskVal mask0) :=
    evalFC_local p s6 2 Ty.u32 ⟨2, maskVal mask0, .const⟩ h2look
  have h2Run : runTask p o (fuel - 4) (.expr s6 (.local s 2 Ty.u32)) =
      .ev (.ok (maskVal mask0) s6) :=
    fc_run_expr p o (fuel - 4) s6 (.local s 2 Ty.u32) (maskVal mask0)
      (by omega) (by fc_depth) h2Eval
  have h3look : Env.lookup s7.env 3 =
      some ⟨3, posVal pos0, .const⟩ := by
    rw [hs7, hs6, hs5, hs4, he0, he0list]; simp [Env.lookup]
  have h3Eval : evalFCExpr p s7 (.local s 3 Ty.u64) =
      some (posVal pos0) :=
    evalFC_local p s7 3 Ty.u64 ⟨3, posVal pos0, .const⟩ h3look
  have h3Run : runTask p o (fuel - 5) (.expr s7 (.local s 3 Ty.u64)) =
      .ev (.ok (posVal pos0) s7) :=
    fc_run_expr p o (fuel - 5) s7 (.local s 3 Ty.u64) (posVal pos0)
      (by omega) (by fc_depth) h3Eval
  have hExtra8 : fcExtraOk ([] : Env) := by
    intro b hb; simp at hb
  have hOuter := run_fcOuterWhile p o hlayout hfunc0 hfunc1 hfunc2 hglob
    pbytes n i0 base0 mask0 pos0 base0 mask0 pos0 ([] : Env) hExtra8
    hn hi0 (fcInv_of_block pbytes n base0 mask0 pos0 hblock hmask hnonzero hpos)
    (fuel - 7) (by omega)
  rw [← hs8fc] at hOuter
  have finishReturn : ∀ (v : Val) (st' : State),
      runTask p o (fuel - 7)
        (.loop s8 (.boolLit s true) none fcWhileBody) =
        .ex (.returned v st') →
      runTask p o fuel (.stmt st0 fcTopBody) =
        .ex (.returned v st') := by
    intro v st' hloop
    have hwhileStmt : runTask p o (fuel - 6) (.stmt s8 fcOuterWhile) =
        .ex (.returned v st') := by
      have h := sc_stmt_while p o (fuel - 6) (by omega) s8 (.boolLit s true)
        none fcWhileBody
      rw [show fuel - 6 - 1 = fuel - 7 by omega] at h
      simpa [fcOuterWhile] using h.trans hloop
    have hbody8 : runTask p o (fuel - 5)
        (.stmt s8 (.seq s fcOuterWhile fcSkip)) =
        .ex (.returned v st') :=
      sc_stmt_seq_returned p o (fuel - 5) (by omega) s8 fcOuterWhile fcSkip
        v st' hwhileStmt
    have hdecl8 : runTask p o (fuel - 4)
        (.stmt s7 (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
          (.seq s fcOuterWhile fcSkip))) =
        .ex (.returned v st') := by
      have hinit : runTask p o (fuel - 4 - 1) (.expr s7 (.local s 3 Ty.u64)) =
          .ev (.ok (posVal pos0) s7) := by
        rw [show fuel - 4 - 1 = fuel - 5 by omega]; exact h3Run
      have hb : runTask p o (fuel - 4 - 1)
          (.stmt { s7 with env := ⟨8, posVal pos0, .var⟩ :: s7.env }
            (.seq s fcOuterWhile fcSkip)) =
          .ex (.returned v st') := by
        rw [show fuel - 4 - 1 = fuel - 5 by omega]
        have : ({ s7 with env := ⟨8, posVal pos0, .var⟩ :: s7.env } : State) = s8 := by rfl
        rw [this]; exact hbody8
      exact sc_stmt_decl p o (fuel - 4) (by omega) s7 .var 8 Ty.u64
        (.local s 3 Ty.u64) (.seq s fcOuterWhile fcSkip) (posVal pos0) s7
        (.ex (.returned v st')) hinit hb
    have hdecl7 : runTask p o (fuel - 3)
        (.stmt s6 (.decl s .var 7 Ty.u32 (.local s 2 Ty.u32)
          (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
            (.seq s fcOuterWhile fcSkip)))) =
        .ex (.returned v st') := by
      have hinit : runTask p o (fuel - 3 - 1) (.expr s6 (.local s 2 Ty.u32)) =
          .ev (.ok (maskVal mask0) s6) := by
        rw [show fuel - 3 - 1 = fuel - 4 by omega]; exact h2Run
      have hb : runTask p o (fuel - 3 - 1)
          (.stmt { s6 with env := ⟨7, maskVal mask0, .var⟩ :: s6.env }
            (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
              (.seq s fcOuterWhile fcSkip))) =
          .ex (.returned v st') := by
        rw [show fuel - 3 - 1 = fuel - 4 by omega]
        have : ({ s6 with env := ⟨7, maskVal mask0, .var⟩ :: s6.env } : State) = s7 := by rfl
        rw [this]; exact hdecl8
      exact sc_stmt_decl p o (fuel - 3) (by omega) s6 .var 7 Ty.u32
        (.local s 2 Ty.u32)
        (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
          (.seq s fcOuterWhile fcSkip))
        (maskVal mask0) s6 (.ex (.returned v st')) hinit hb
    have hdecl6 : runTask p o (fuel - 2)
        (.stmt s5 (.decl s .var 6 Ty.u64 (.local s 1 Ty.u64)
          (.decl s .var 7 Ty.u32 (.local s 2 Ty.u32)
            (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
              (.seq s fcOuterWhile fcSkip))))) =
        .ex (.returned v st') := by
      have hinit : runTask p o (fuel - 2 - 1) (.expr s5 (.local s 1 Ty.u64)) =
          .ev (.ok (baseVal base0) s5) := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]; exact h1Run
      have hb : runTask p o (fuel - 2 - 1)
          (.stmt { s5 with env := ⟨6, baseVal base0, .var⟩ :: s5.env }
            (.decl s .var 7 Ty.u32 (.local s 2 Ty.u32)
              (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
                (.seq s fcOuterWhile fcSkip)))) =
          .ex (.returned v st') := by
        rw [show fuel - 2 - 1 = fuel - 3 by omega]
        have : ({ s5 with env := ⟨6, baseVal base0, .var⟩ :: s5.env } : State) = s6 := by rfl
        rw [this]; exact hdecl7
      exact sc_stmt_decl p o (fuel - 2) (by omega) s5 .var 6 Ty.u64
        (.local s 1 Ty.u64)
        (.decl s .var 7 Ty.u32 (.local s 2 Ty.u32)
          (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
            (.seq s fcOuterWhile fcSkip)))
        (baseVal base0) s5 (.ex (.returned v st')) hinit hb
    have hdecl5 : runTask p o (fuel - 1)
        (.stmt s4 (.decl s .const 5 Ty.u64 nFieldExpr
          (.decl s .var 6 Ty.u64 (.local s 1 Ty.u64)
            (.decl s .var 7 Ty.u32 (.local s 2 Ty.u32)
              (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
                (.seq s fcOuterWhile fcSkip)))))) =
        .ex (.returned v st') := by
      have hinit : runTask p o (fuel - 1 - 1) (.expr s4 nFieldExpr) =
          .ev (.ok (nVal n) s4) := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]; exact hnRun
      have hb : runTask p o (fuel - 1 - 1)
          (.stmt { s4 with env := ⟨5, nVal n, .const⟩ :: s4.env }
            (.decl s .var 6 Ty.u64 (.local s 1 Ty.u64)
              (.decl s .var 7 Ty.u32 (.local s 2 Ty.u32)
                (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
                  (.seq s fcOuterWhile fcSkip))))) =
          .ex (.returned v st') := by
        rw [show fuel - 1 - 1 = fuel - 2 by omega]
        have : ({ s4 with env := ⟨5, nVal n, .const⟩ :: s4.env } : State) = s5 := by rfl
        rw [this]; exact hdecl6
      exact sc_stmt_decl p o (fuel - 1) (by omega) s4 .const 5 Ty.u64
        nFieldExpr
        (.decl s .var 6 Ty.u64 (.local s 1 Ty.u64)
          (.decl s .var 7 Ty.u32 (.local s 2 Ty.u32)
            (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
              (.seq s fcOuterWhile fcSkip))))
        (nVal n) s4 (.ex (.returned v st')) hinit hb
    have hdecl4 : runTask p o fuel (.stmt st0 fcTopBody) =
        .ex (.returned v st') := by
      have hinit : runTask p o (fuel - 1) (.expr st0 docFieldExpr) =
          .ev (.ok docVal st0) := hdocRun
      have hb : runTask p o (fuel - 1)
          (.stmt { st0 with env := ⟨4, docVal, .const⟩ :: st0.env }
            (.decl s .const 5 Ty.u64 nFieldExpr
              (.decl s .var 6 Ty.u64 (.local s 1 Ty.u64)
                (.decl s .var 7 Ty.u32 (.local s 2 Ty.u32)
                  (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
                    (.seq s fcOuterWhile fcSkip)))))) =
          .ex (.returned v st') := by
        have : ({ st0 with env := ⟨4, docVal, .const⟩ :: st0.env } : State) = s4 := by rfl
        rw [this]; exact hdecl5
      exact sc_stmt_decl p o fuel (by omega) st0 .const 4 docTy
        docFieldExpr
        (.decl s .const 5 Ty.u64 nFieldExpr
          (.decl s .var 6 Ty.u64 (.local s 1 Ty.u64)
            (.decl s .var 7 Ty.u32 (.local s 2 Ty.u32)
              (.decl s .var 8 Ty.u64 (.local s 3 Ty.u64)
                (.seq s fcOuterWhile fcSkip)))))
        docVal st0 (.ex (.returned v st')) hinit hb
    simpa [fcTopBody] using hdecl4
  rw [show findCloseModel pbytes n base0 mask0 pos0 =
      tailCloseModel pbytes n pos0 from rfl]
  cases hm : tailCloseModel pbytes n pos0 with
  | some q =>
      rw [hm] at hOuter
      obtain ⟨v, st', hloop, hv, hheap', hdef', hnext'⟩ := hOuter
      refine ⟨v, st', ?_, hv, hheap', hdef', hnext'⟩
      have hret := finishReturn v st' hloop
      simpa [hbody, findCloseFunc_body_eq] using hret
  | none =>
      rw [hm] at hOuter
      obtain ⟨st', hloop, hheap', hdef', hnext'⟩ := hOuter
      refine ⟨st', ?_, hheap', hdef', hnext'⟩
      have hret := finishReturn (.err tailCloseRetTy refusedCode) st' hloop
      simpa [hbody, findCloseFunc_body_eq] using hret

/-- A call to the `findClose` function of any program with the same layout,
globals, and `fail`/`tailClose`/`specialMask` function identities denotes the
closing-quote scan and restores the caller's environment and defer stack.
`hblock`, `hmask`, `hnonzero`, and `hpos` say the call starts at a full
32-byte block whose special-byte mask is `mask0` and at its least set bit (the
invariant of the caller's block load); `hn` keeps `n + 34` within `u64` for the
guard and tail-close arithmetic; `hb`, `hm`, and `hp` fit the `u64`/`u32`
argument widths; and `hi0` fits the packed allocation identity. -/
theorem findCloseFunc_call_denotation
    (p : Program) (o : ExternOracle) (fid : Nat) (f : Func)
    (hfunc : p.func? fid = some f)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hfunc2 : p.func? 2 = some specialMaskId2Func)
    (hglob : p.globals = tailCloseGlobals)
    (hparams : f.params = findCloseFunc.params)
    (hfret : f.ret = findCloseFunc.ret)
    (hbody : f.body = findCloseFunc.body)
    (pbytes : Nat -> UInt8) (n i0 base0 mask0 pos0 : Nat)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hb : base0 < 2 ^ 64) (hm : mask0 < 2 ^ 32) (hp : pos0 < 2 ^ 64)
    (hblock : base0 + 32 ≤ n)
    (hmask : mask0 = fcBlockMask pbytes base0)
    (hnonzero : mask0 ≠ 0)
    (hpos : pos0 = base0 + ctzNatAux mask0 32)
    (st : State) (hheap : st.heap = parserDocHeap pbytes n i0)
    (hnext : st.nextAlloc = 0)
    (F : Nat) (hF : 4310 + 3 * n ≤ F) :
    let args : List Val :=
      [.singlePtr parserPtr parserTy, .scalar (.int false 64 base0),
       .scalar (.int false 32 mask0), .scalar (.int false 64 pos0)]
    match findCloseModel pbytes n base0 mask0 pos0 with
    | some q =>
        runTask p o F (.call fid args st) =
          .run (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
            { st with heap := parserDocHeap pbytes n i0 })
    | none =>
        runTask p o F (.call fid args st) =
          .run (.ok (.err tailCloseRetTy refusedCode)
            { st with heap := tailCloseFailHeap pbytes n i0 }) := by
  let args : List Val :=
    [.singlePtr parserPtr parserTy, .scalar (.int false 64 base0),
     .scalar (.int false 32 mask0), .scalar (.int false 64 pos0)]
  let stParam : State :=
    { st with env := Env.ofParams f.params args, defers := [] }
  have hlen : args.length = f.params.length := by
    simp [args, hparams, findCloseFunc]
  have hbodyRun := run_findCloseBody p o hlayout hfunc0 hfunc1 hfunc2 hglob
    f hparams hbody pbytes n i0 base0 mask0 pos0 hn hi0 hb hm hp hblock
    hmask hnonzero hpos stParam rfl (by simpa [stParam] using hheap) rfl
    (by simpa [stParam] using hnext) (F - 2) (by omega)
  have hstateDoc : ∀ (stBody : State),
      stBody.heap = parserDocHeap pbytes n i0 →
      stBody.nextAlloc = 0 →
      ({ stBody with env := st.env, defers := st.defers } : State) =
        { st with heap := parserDocHeap pbytes n i0 } := by
    intro stBody hh hnxt
    cases st with
    | mk env heap defers nextAlloc =>
        cases stBody with
        | mk envB heapB defersB nextAllocB =>
            simp_all
  have hstateFail : ∀ (stBody : State),
      stBody.heap = tailCloseFailHeap pbytes n i0 →
      stBody.nextAlloc = 0 →
      ({ stBody with env := st.env, defers := st.defers } : State) =
        { st with heap := tailCloseFailHeap pbytes n i0 } := by
    intro stBody hh hnxt
    cases st with
    | mk env heap defers nextAlloc =>
        cases stBody with
        | mk envB heapB defersB nextAllocB =>
            simp_all
  have hblockRun : ∀ (v : Val) (stBody : State),
      stBody.defers = [] →
      runTask p o (F - 2)
        (.stmt stParam f.body) = .ex (.returned v stBody) →
      runTask p o (F - 1)
        (.stmt stParam (Stmt.block f.span f.body)) =
        .ex (.returned v stBody) := by
    intro v stBody hdefB hrun
    have hrun' : runTask p o (F - 1 - 1)
        (.stmt { stParam with defers := [] } f.body) =
        .ex (.returned v stBody) := by
      rw [show F - 1 - 1 = F - 2 by omega]
      simpa [stParam] using hrun
    have h := sc_stmt_block_returned p o (F - 1) (by omega) stParam
      f.span f.body v stBody hrun' hdefB
    have hst : ({ stBody with defers := stParam.defers } : State) = stBody := by
      cases stBody with
      | mk env heap defers nextAlloc =>
          have hd : defers = [] := hdefB
          simp [stParam, hd]
    have h' := h
    rw [hst] at h'
    simpa [stParam] using h'
  have hfretEq : f.ret = tailCloseRetTy := by
    rw [hfret]; rfl
  have htyOkUnion : ∀ (q : Nat),
      (Val.ok tailCloseRetTy (.scalar (.int false 64 q)) : Val).hasTy f.ret =
        true := by
    intro q
    rw [hfretEq]
    simp [Val.hasTy, Val.ty?, ty_beq_self]
  have htyErrUnion :
      (Val.err tailCloseRetTy refusedCode : Val).hasTy f.ret = true := by
    rw [hfretEq]
    simp [Val.hasTy, Val.ty?, ty_beq_self]
  cases hm : findCloseModel pbytes n base0 mask0 pos0 with
  | some q =>
      rw [hm] at hbodyRun
      obtain ⟨v, stBody, hrun, hv, hheapB, hdefB, hnextB⟩ := hbodyRun
      have hblock := hblockRun v stBody hdefB hrun
      rcases hv with hv | hv
      · subst v
        have hty := htyOkUnion q
        have hcall := runTask_call_returned p o (F - 1) fid args st f
          (.ok tailCloseRetTy (.scalar (.int false 64 q))) stBody
          hfunc hlen (by simpa [stParam] using hblock) hty
        have hstEq := hstateDoc stBody hheapB hnextB
        have hcallF : runTask p o F (.call fid args st) =
            .run (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { stBody with env := st.env, defers := st.defers }) := by
          have h' := hcall
          rwa [show F - 1 + 1 = F by omega] at h'
        have hresult : runTask p o F (.call fid
            [.singlePtr parserPtr parserTy, .scalar (.int false 64 base0),
             .scalar (.int false 32 mask0), .scalar (.int false 64 pos0)] st) =
            .run (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { st with heap := parserDocHeap pbytes n i0 }) := by
          rw [hcallF, hstEq]
        dsimp only
        simpa [args] using hresult
      · subst v
        have hvok : (Val.scalar (.int false 64 q) : Val).hasTy Ty.u64 = true := by
          simp [Val.hasTy, Val.ty?, ty_beq_self]
        have hnotret : (Val.scalar (.int false 64 q) : Val).hasTy
            (tailCloseRetTy) = false := by
          simp [Val.hasTy, Val.ty?, tailCloseRetTy]
          decide
        have hretTy : f.ret = .errorUnion scanErrorCodes Ty.u64 := by
          rw [hfretEq]; rfl
        have hcall := sc_call_errorUnion_ok p o F (by omega) fid args st f
          scanErrorCodes Ty.u64
          (.scalar (.int false 64 q)) stBody
          hfunc hlen hretTy hvok hnotret
          (by simpa [stParam] using hblock)
        have hstEq := hstateDoc stBody hheapB hnextB
        have hcall' : runTask p o F (.call fid args st) =
            .run (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { stBody with env := st.env, defers := st.defers }) := by
          have h' := hcall
          rw [hfretEq] at h'
          simpa [tailCloseRetTy, findCloseFunc] using h'
        have hresult : runTask p o F (.call fid
            [.singlePtr parserPtr parserTy, .scalar (.int false 64 base0),
             .scalar (.int false 32 mask0), .scalar (.int false 64 pos0)] st) =
            .run (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
              { st with heap := parserDocHeap pbytes n i0 }) := by
          rw [hcall', hstEq]
        dsimp only
        simpa [args] using hresult
  | none =>
      rw [hm] at hbodyRun
      obtain ⟨stBody, hrun, hheapB, hdefB, hnextB⟩ := hbodyRun
      have hblock := hblockRun (.err tailCloseRetTy refusedCode) stBody hdefB hrun
      have hcall := runTask_call_returned p o (F - 1) fid args st f
        (.err tailCloseRetTy refusedCode) stBody
        hfunc hlen (by simpa [stParam] using hblock) htyErrUnion
      have hstEq := hstateFail stBody hheapB hnextB
      have hcallF : runTask p o F (.call fid args st) =
          .run (.ok (.err tailCloseRetTy refusedCode)
            { stBody with env := st.env, defers := st.defers }) := by
        have h' := hcall
        rwa [show F - 1 + 1 = F by omega] at h'
      have hresult : runTask p o F (.call fid
          [.singlePtr parserPtr parserTy, .scalar (.int false 64 base0),
           .scalar (.int false 32 mask0), .scalar (.int false 64 pos0)] st) =
          .run (.ok (.err tailCloseRetTy refusedCode)
            { st with heap := tailCloseFailHeap pbytes n i0 }) := by
        rw [hcallF, hstEq]
      dsimp only
      simpa [args] using hresult

theorem findClose_program_wf : findCloseProgram.wf = true := by
  decide

/-- The shipped `findClose` entry denotes the closing-quote scan and refuses
through `TailClose` when no quote occurs before the document end. The
preconditions are the valid starting-block state: `hblock` is a full 32-byte
block, `hmask` its source special-byte mask, `hnonzero` its nonzero mask, and
`hpos` the least set special bit; `hn`, `hb`, `hm`, `hp`, and `hi0` are the
corresponding `u64`, `u32`, and allocation-identity bounds. -/
theorem findClose_program_denotation
    (pbytes : Nat → UInt8) (n i0 base0 mask0 pos0 : Nat)
    (hn : n + 34 < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hb : base0 < 2 ^ 64) (hm : mask0 < 2 ^ 32) (hp : pos0 < 2 ^ 64)
    (hblock : base0 + 32 ≤ n)
    (hmask : mask0 = fcBlockMask pbytes base0)
    (hnonzero : mask0 ≠ 0)
    (hpos : pos0 = base0 + ctzNatAux mask0 32) :
    ∃ v st, call findCloseProgram ExternOracle.never (findCloseFuel n) 3
        [.singlePtr parserPtr parserTy, .scalar (.int false 64 base0),
         .scalar (.int false 32 mask0), .scalar (.int false 64 pos0)]
        (parserDocStartState pbytes n i0) = .ok v st ∧
      (match findCloseModel pbytes n base0 mask0 pos0 with
       | some j => v = .ok tailCloseRetTy (.scalar (.int false 64 j)) ∧
           st = { initialState with heap := parserDocHeap pbytes n i0 }
       | none => v = .err tailCloseRetTy refusedCode ∧
           st = { initialState with heap := tailCloseFailHeap pbytes n i0 }) := by
  let p : Program := findCloseProgram
  let o : ExternOracle := ExternOracle.never
  have hfunc3 : p.func? 3 = some findCloseFunc := by
    simp [p, findCloseProgram, Program.func?, failFunc, tailCloseFunc,
      specialMaskId2Func, findCloseFunc]
  have hfunc0 : p.func? 0 = some failFunc := by
    simp [p, findCloseProgram, Program.func?, failFunc, tailCloseFunc,
      specialMaskId2Func, findCloseFunc]
  have hfunc1 : p.func? 1 = some tailCloseFunc := by
    simp [p, findCloseProgram, Program.func?, failFunc, tailCloseFunc,
      specialMaskId2Func, findCloseFunc]
  have hfunc2 : p.func? 2 = some specialMaskId2Func := by
    simp [p, findCloseProgram, Program.func?, failFunc, tailCloseFunc,
      specialMaskId2Func, findCloseFunc]
  have hlayout : p.layout = parserErrorLayout := rfl
  have hglob : p.globals = tailCloseGlobals := rfl
  have hstHeap : (parserDocStartState pbytes n i0).heap =
      parserDocHeap pbytes n i0 := rfl
  have hstNext : (parserDocStartState pbytes n i0).nextAlloc = 0 := rfl
  have hF : 4310 + 3 * n ≤ findCloseFuel n := by
    unfold findCloseFuel
    omega
  have hcall := findCloseFunc_call_denotation p o 3 findCloseFunc
    hfunc3 hlayout hfunc0 hfunc1 hfunc2 hglob rfl rfl rfl
    pbytes n i0 base0 mask0 pos0 hn hi0 hb hm hp hblock hmask hnonzero hpos
    (parserDocStartState pbytes n i0) hstHeap hstNext (findCloseFuel n) hF
  rw [show findCloseModel pbytes n base0 mask0 pos0 =
      tailCloseModel pbytes n pos0 from rfl] at hcall
  rw [show findCloseModel pbytes n base0 mask0 pos0 =
      tailCloseModel pbytes n pos0 from rfl]
  cases hm : tailCloseModel pbytes n pos0 with
  | some j =>
      rw [hm] at hcall
      have hcall' : call findCloseProgram ExternOracle.never
          (findCloseFuel n) 3
          [.singlePtr parserPtr parserTy, .scalar (.int false 64 base0),
           .scalar (.int false 32 mask0), .scalar (.int false 64 pos0)]
          (parserDocStartState pbytes n i0) =
          .ok (.ok tailCloseRetTy (.scalar (.int false 64 j)))
            { initialState with heap := parserDocHeap pbytes n i0 } := by
        simp only [call]
        have hres : runTask p o (findCloseFuel n)
            (.call 3
              [.singlePtr parserPtr parserTy, .scalar (.int false 64 base0),
               .scalar (.int false 32 mask0), .scalar (.int false 64 pos0)]
              (parserDocStartState pbytes n i0)) =
            .run (.ok (.ok tailCloseRetTy (.scalar (.int false 64 j)))
              { initialState with heap := parserDocHeap pbytes n i0 }) := by
          simpa [p, o, parserDocStartState] using hcall
        rw [hres]
        rfl
      refine ⟨.ok tailCloseRetTy (.scalar (.int false 64 j)),
        { initialState with heap := parserDocHeap pbytes n i0 }, ?_, rfl, ?_⟩
      · simpa using hcall'
      · simp
  | none =>
      rw [hm] at hcall
      have hcall' : call findCloseProgram ExternOracle.never
          (findCloseFuel n) 3
          [.singlePtr parserPtr parserTy, .scalar (.int false 64 base0),
           .scalar (.int false 32 mask0), .scalar (.int false 64 pos0)]
          (parserDocStartState pbytes n i0) =
          .ok (.err tailCloseRetTy refusedCode)
            { initialState with heap := tailCloseFailHeap pbytes n i0 } := by
        simp only [call]
        have hres : runTask p o (findCloseFuel n)
            (.call 3
              [.singlePtr parserPtr parserTy, .scalar (.int false 64 base0),
               .scalar (.int false 32 mask0), .scalar (.int false 64 pos0)]
              (parserDocStartState pbytes n i0)) =
            .run (.ok (.err tailCloseRetTy refusedCode)
              { initialState with heap := tailCloseFailHeap pbytes n i0 }) := by
          simpa [p, o, parserDocStartState] using hcall
        rw [hres]
        rfl
      refine ⟨.err tailCloseRetTy refusedCode,
        { initialState with heap := tailCloseFailHeap pbytes n i0 }, ?_, rfl, ?_⟩
      · simpa using hcall'
      · simp

private def wQuote : Nat → UInt8 :=
  fun i => if i = 0 then 0x22 else 0x61

private def wEscaped : Nat → UInt8 :=
  fun i => if i = 0 then 0x5C else if i = 1 then 0x22
    else if i = 2 then 0x22 else 0x61

private def wCross : Nat → UInt8 :=
  fun i => if i = 0 then 0x01 else if i = 34 then 0x22 else 0x61

private def wRefuse : Nat → UInt8 :=
  fun i => if i = 0 then 0x01 else 0x61

private theorem wQuote_mask : fcBlockMask wQuote 0 = 1 := by decide

private theorem wQuote_ctz : ctzNatAux (fcBlockMask wQuote 0) 32 = 0 := by
  rw [wQuote_mask]; decide

private theorem wEscaped_mask : fcBlockMask wEscaped 0 = 7 := by decide

private theorem wEscaped_ctz :
    ctzNatAux (fcBlockMask wEscaped 0) 32 = 0 := by
  rw [wEscaped_mask]; decide

private theorem wCross_mask : fcBlockMask wCross 0 = 1 := by decide

private theorem wCross_ctz : ctzNatAux (fcBlockMask wCross 0) 32 = 0 := by
  rw [wCross_mask]; decide

private theorem wRefuse_mask : fcBlockMask wRefuse 0 = 1 := by decide

private theorem wRefuse_ctz :
    ctzNatAux (fcBlockMask wRefuse 0) 32 = 0 := by
  rw [wRefuse_mask]; decide

theorem witness_findClose_immediate_quote :
    findCloseModel wQuote 40 0 (fcBlockMask wQuote 0) 0 = some 0 ∧
    ∃ v st, call findCloseProgram ExternOracle.never (findCloseFuel 40) 3
        [.singlePtr parserPtr parserTy, .scalar (.int false 64 0),
         .scalar (.int false 32 (fcBlockMask wQuote 0)),
         .scalar (.int false 64 0)]
        (parserDocStartState wQuote 40 0) = .ok v st ∧
      v = .ok tailCloseRetTy (.scalar (.int false 64 0)) ∧
      st = { initialState with heap := parserDocHeap wQuote 40 0 } := by
  have hmodel : findCloseModel wQuote 40 0 (fcBlockMask wQuote 0) 0 = some 0 := by
    unfold findCloseModel
    apply tailCloseModel_quote
    · decide
    · decide
  have hden := findClose_program_denotation wQuote 40 0 0 (fcBlockMask wQuote 0) 0
    (by decide) (by decide) (by decide)
    (by rw [wQuote_mask]; decide) (by decide) (by decide) rfl
    (by rw [wQuote_mask]; decide)
    (by rw [wQuote_ctz])
  obtain ⟨v, st, hcall, hres⟩ := hden
  rw [hmodel] at hres
  obtain ⟨hv, hst⟩ := hres
  exact ⟨hmodel, v, st, hcall, hv, hst⟩

theorem witness_findClose_escaped_quote :
    findCloseModel wEscaped 40 0 (fcBlockMask wEscaped 0) 0 = some 2 ∧
    ∃ v st, call findCloseProgram ExternOracle.never (findCloseFuel 40) 3
        [.singlePtr parserPtr parserTy, .scalar (.int false 64 0),
         .scalar (.int false 32 (fcBlockMask wEscaped 0)),
         .scalar (.int false 64 0)]
        (parserDocStartState wEscaped 40 0) = .ok v st ∧
      v = .ok tailCloseRetTy (.scalar (.int false 64 2)) ∧
      st = { initialState with heap := parserDocHeap wEscaped 40 0 } := by
  have hmodel : findCloseModel wEscaped 40 0 (fcBlockMask wEscaped 0) 0 = some 2 := by
    unfold findCloseModel
    have hb0 : wEscaped 0 = 0x5C := by decide
    have hstep := tailCloseModel_backslash wEscaped 40 0 (by decide) hb0
    rw [hstep]
    apply tailCloseModel_quote
    · decide
    · decide
  have hden := findClose_program_denotation wEscaped 40 0 0 (fcBlockMask wEscaped 0) 0
    (by decide) (by decide) (by decide)
    (by rw [wEscaped_mask]; decide) (by decide) (by decide) rfl
    (by rw [wEscaped_mask]; decide)
    (by rw [wEscaped_ctz])
  obtain ⟨v, st, hcall, hres⟩ := hden
  rw [hmodel] at hres
  obtain ⟨hv, hst⟩ := hres
  exact ⟨hmodel, v, st, hcall, hv, hst⟩

theorem witness_findClose_block_crossing :
    findCloseModel wCross 40 0 (fcBlockMask wCross 0) 0 = some 34 ∧
    ∃ v st, call findCloseProgram ExternOracle.never (findCloseFuel 40) 3
        [.singlePtr parserPtr parserTy, .scalar (.int false 64 0),
         .scalar (.int false 32 (fcBlockMask wCross 0)),
         .scalar (.int false 64 0)]
        (parserDocStartState wCross 40 0) = .ok v st ∧
      v = .ok tailCloseRetTy (.scalar (.int false 64 34)) ∧
      st = { initialState with heap := parserDocHeap wCross 40 0 } := by
  have hmodel : findCloseModel wCross 40 0 (fcBlockMask wCross 0) 0 = some 34 := by
    unfold findCloseModel
    have h0q : wCross 0 ≠ 0x22 := by decide
    have h0b : wCross 0 ≠ 0x5C := by decide
    have hstep := tailCloseModel_other wCross 40 0 (by decide) h0q h0b
    rw [hstep]
    have hskip := tailCloseModel_skip_range wCross 40 1 34 (by decide) (by decide)
      (by
        intro j hj1 hj2
        have hj0 : j ≠ 0 := by omega
        have hj34 : j ≠ 34 := by omega
        simp [wCross, hj0, hj34])
    rw [hskip]
    apply tailCloseModel_quote
    · decide
    · decide
  have hden := findClose_program_denotation wCross 40 0 0 (fcBlockMask wCross 0) 0
    (by decide) (by decide) (by decide)
    (by rw [wCross_mask]; decide) (by decide) (by decide) rfl
    (by rw [wCross_mask]; decide)
    (by rw [wCross_ctz])
  obtain ⟨v, st, hcall, hres⟩ := hden
  rw [hmodel] at hres
  obtain ⟨hv, hst⟩ := hres
  exact ⟨hmodel, v, st, hcall, hv, hst⟩

theorem witness_findClose_tail_refusal :
    findCloseModel wRefuse 40 0 (fcBlockMask wRefuse 0) 0 = none ∧
    ∃ v st, call findCloseProgram ExternOracle.never (findCloseFuel 40) 3
        [.singlePtr parserPtr parserTy, .scalar (.int false 64 0),
         .scalar (.int false 32 (fcBlockMask wRefuse 0)),
         .scalar (.int false 64 0)]
        (parserDocStartState wRefuse 40 0) = .ok v st ∧
      v = .err tailCloseRetTy refusedCode ∧
      st = { initialState with heap := tailCloseFailHeap wRefuse 40 0 } := by
  have hmodel : findCloseModel wRefuse 40 0 (fcBlockMask wRefuse 0) 0 = none := by
    unfold findCloseModel
    have h0q : wRefuse 0 ≠ 0x22 := by decide
    have h0b : wRefuse 0 ≠ 0x5C := by decide
    have hstep := tailCloseModel_other wRefuse 40 0 (by decide) h0q h0b
    rw [hstep]
    have hskip := tailCloseModel_skip_range wRefuse 40 1 40 (by decide) (by decide)
      (by
        intro j hj1 hj2
        have hj0 : j ≠ 0 := by omega
        simp [wRefuse, hj0])
    rw [hskip]
    exact tailCloseModel_ge wRefuse 40 40 (by decide)
  have hden := findClose_program_denotation wRefuse 40 0 0 (fcBlockMask wRefuse 0) 0
    (by decide) (by decide) (by decide)
    (by rw [wRefuse_mask]; decide) (by decide) (by decide) rfl
    (by rw [wRefuse_mask]; decide)
    (by rw [wRefuse_ctz])
  obtain ⟨v, st, hcall, hres⟩ := hden
  rw [hmodel] at hres
  obtain ⟨hv, hst⟩ := hres
  exact ⟨hmodel, v, st, hcall, hv, hst⟩

end Zjson.Theory.ZigSubset.SourceClosure
