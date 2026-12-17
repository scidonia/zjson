/-
The demo core functions the lowering is checked against, and the module they
lower to.

Each fixture is a hand-written `Core.Func` that satisfies `Core.Func.wf`.
Together they use every expression and statement constructor, with spans at
`⟨0, 0⟩` because they locate lowering errors rather than source text.
-/

import Zjson.Lowering.Emit.Function

namespace Zjson.Lowering.Emit

open LeanLLVM

/-- The span of every constructed node; these fixtures have no source text. -/
private def sp : Core.Span := ⟨0, 0⟩

/-- Copy the nonzero bytes of `src` into `dst`, returning how many were written. -/
def packNonzero : Core.Func :=
  { span := sp
    name := "packNonzero"
    params :=
      [ { span := sp, id := 0, ty := .sliceConstU8 },
        { span := sp, id := 1, ty := .sliceU8 } ]
    ret := .usize
    body :=
      .decl sp .var 2 .usize (.usizeLit sp 0)
        (.decl sp .var 3 .usize (.usizeLit sp 0)
          (.seq sp
            (.while sp
              (.cmp sp .lt (.local sp 2 .usize) (.len sp (.local sp 0 .sliceConstU8)))
              (.seq sp
                (.decl sp .const 4 .u8
                  (.loadByte sp (.local sp 0 .sliceConstU8) (.local sp 2 .usize))
                  (.ite sp
                    (.cmp sp .ne (.local sp 4 .u8) (.u8Lit sp 0))
                    (.seq sp
                      (.store sp (.local sp 1 .sliceU8) (.local sp 3 .usize)
                        (.local sp 4 .u8))
                      (.assign sp 3 (.add sp (.local sp 3 .usize) (.usizeLit sp 1))))
                    (.skip sp)))
                (.assign sp 2 (.add sp (.local sp 2 .usize) (.usizeLit sp 1)))))
            (.ret sp (.local sp 3 .usize)))) }

/-- Every admitted coercion, including the three that emit no instruction. -/
def coercions : Core.Func :=
  { span := sp
    name := "coercions"
    params :=
      [ { span := sp, id := 0, ty := .u8 },
        { span := sp, id := 1, ty := .u32 },
        { span := sp, id := 2, ty := .u64 },
        { span := sp, id := 3, ty := .usize },
        { span := sp, id := 4, ty := .sliceU8 } ]
    ret := .u64
    body :=
      .decl sp .const 5 .u32 (.coerce sp .u8ToU32 (.local sp 0 .u8))
        (.decl sp .const 6 .u64 (.coerce sp .u8ToU64 (.local sp 0 .u8))
          (.decl sp .const 7 .usize (.coerce sp .u8ToUsize (.local sp 0 .u8))
            (.decl sp .const 8 .u64 (.coerce sp .u32ToU64 (.local sp 1 .u32))
              (.decl sp .const 9 .usize (.coerce sp .u32ToUsize (.local sp 1 .u32))
                (.decl sp .const 10 .usize (.coerce sp .u64ToUsize (.local sp 2 .u64))
                  (.decl sp .const 11 .sliceConstU8
                    (.coerce sp .sliceU8ToConst (.local sp 4 .sliceU8))
                    (.ret sp (.coerce sp .usizeToU64 (.local sp 3 .usize))))))))) }

/-- The length of the subslice `s[lo..hi]`. -/
def viewLen : Core.Func :=
  { span := sp
    name := "viewLen"
    params :=
      [ { span := sp, id := 0, ty := .sliceU8 },
        { span := sp, id := 1, ty := .usize },
        { span := sp, id := 2, ty := .usize } ]
    ret := .usize
    body :=
      .decl sp .const 3 .sliceU8
        (.subslice sp (.local sp 0 .sliceU8) (.local sp 1 .usize) (.local sp 2 .usize))
        (.ret sp (.len sp (.local sp 3 .sliceU8))) }

/-- Wrapping and plain arithmetic at two widths. -/
def arith : Core.Func :=
  { span := sp
    name := "arith"
    params :=
      [ { span := sp, id := 0, ty := .u32 },
        { span := sp, id := 1, ty := .u32 },
        { span := sp, id := 2, ty := .u64 },
        { span := sp, id := 3, ty := .u64 } ]
    ret := .u64
    body :=
      .decl sp .var 4 .u32 (.addWrap sp (.local sp 0 .u32) (.local sp 1 .u32))
        (.decl sp .var 5 .u64 (.sub sp (.local sp 2 .u64) (.local sp 3 .u64))
          (.seq sp
            (.assign sp 4 (.add sp (.local sp 4 .u32) (.local sp 1 .u32)))
            (.ret sp (.add sp (.local sp 5 .u64)
              (.coerce sp .u32ToU64 (.local sp 4 .u32)))))) }

/-- All six comparison predicates, with `ge` as the result. -/
def cmpAll : Core.Func :=
  { span := sp
    name := "cmpAll"
    params :=
      [ { span := sp, id := 0, ty := .u32 },
        { span := sp, id := 1, ty := .u32 } ]
    ret := .bool
    body :=
      .decl sp .const 2 .bool (.cmp sp .eq (.local sp 0 .u32) (.local sp 1 .u32))
        (.decl sp .const 3 .bool (.cmp sp .ne (.local sp 0 .u32) (.local sp 1 .u32))
          (.decl sp .const 4 .bool (.cmp sp .lt (.local sp 0 .u32) (.local sp 1 .u32))
            (.decl sp .const 5 .bool (.cmp sp .le (.local sp 0 .u32) (.local sp 1 .u32))
              (.decl sp .const 6 .bool (.cmp sp .gt (.local sp 0 .u32) (.local sp 1 .u32))
                (.ret sp (.cmp sp .ge (.local sp 0 .u32) (.local sp 1 .u32))))))) }

/-- Literals at every width, with both arms returning. -/
def literals : Core.Func :=
  { span := sp
    name := "literals"
    params := [ { span := sp, id := 0, ty := .u8 } ]
    ret := .usize
    body :=
      .decl sp .const 1 .bool (.boolLit sp true)
        (.decl sp .const 2 .u32 (.u32Lit sp 7)
          (.decl sp .const 3 .u32 (.add sp (.local sp 2 .u32) (.u32Lit sp 3))
            (.decl sp .const 4 .bool
              (.cmp sp .eq (.local sp 1 .bool) (.boolLit sp true))
              (.decl sp .const 5 .u64 (.u64Lit sp 18446744073709551615)
                (.ite sp (.local sp 4 .bool)
                  (.ret sp (.coerce sp .u8ToUsize (.local sp 0 .u8)))
                  (.ret sp (.coerce sp .u64ToUsize (.local sp 5 .u64)))))))) }

/-- A block around a skip, then the identity. -/
def blocksSkip : Core.Func :=
  { span := sp
    name := "blocksSkip"
    params := [ { span := sp, id := 0, ty := .usize } ]
    ret := .usize
    body :=
      .seq sp (.block sp (.skip sp)) (.ret sp (.local sp 0 .usize)) }

/-- A conditional whose arms both assign the same local. -/
def mutate : Core.Func :=
  { span := sp
    name := "mutate"
    params := [ { span := sp, id := 0, ty := .usize } ]
    ret := .usize
    body :=
      .decl sp .var 1 .usize (.usizeLit sp 0)
        (.seq sp
          (.ite sp (.cmp sp .eq (.local sp 0 .usize) (.usizeLit sp 0))
            (.assign sp 1 (.usizeLit sp 1))
            (.assign sp 1 (.usizeLit sp 2)))
          (.ret sp (.local sp 1 .usize))) }

/-- The demo functions in the order the checks use them. -/
def demoFuncs : List Core.Func :=
  [packNonzero, coercions, viewLen, arith, cmpAll, literals, blocksSkip, mutate]

/-- The demo functions lowered as one module. -/
def demoModule : Except LowerError Module := do
  let functions ← demoFuncs.mapM lower
  pure { decls := [], functions := functions }

end Zjson.Lowering.Emit
