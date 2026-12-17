/-
A sanitized pure example for the subset semantics.

The example exercises optionals and `orelse` (`addOrZero`), and finite error
sets, error unions, `catch`, comparison, subtraction, and a first-order call
(`subChecked`, `subOr`). It allocates nothing, calls no extern function, and
uses no float or SIMD. Only `addOrZero` is defined here; `subChecked` and
`subOr` appear only as prose in the decision record. The admission, concrete
run, and `Refines` proofs are open Z3/Z7 obligations, not claims about any
shipped Zig. The cheap proved properties in this item are in `Witness.lean`
(`Val.ofIntAt?_ty`, `Ptr.write?_const`, `Slice.subslice?_sound`) and the
`Program.wf` projections.
-/

import Zjson.Theory.ZigSubset.Contract

namespace Zjson.Theory.ZigSubset

def S (a b : Nat) : Span := ⟨a, b⟩

abbrev U32 : Ty := .int false 32
abbrev FailU32 : Ty := .errorUnion [0] U32

def v0 : Val := .scalar (.int false 32 0)
def v1 : Val := .scalar (.int false 32 1)
def v2 : Val := .scalar (.int false 32 2)
def v3 : Val := .scalar (.int false 32 3)
def v5 : Val := .scalar (.int false 32 5)
def v7 : Val := .scalar (.int false 32 7)

def some7 : Val := .opt U32 (some v7)
def nonev : Val := .opt U32 none

/-! ## `fn addOrZero(a: ?u32) u32 { return a orelse 0; }` -/

def addOrZero : Func :=
  { span := S 0 60
    id := 0
    params := [⟨S 12 25, 0, .optional U32⟩]
    ret := U32
    body :=
      .ret (S 35 58)
        (.orelseE (S 42 58) U32
          (.local (S 42 43) 0 (.optional U32))
          (.intLit (S 57 58) U32 0)) }

def addOrZeroProgram : Program :=
  { funcs := [addOrZero]
    externs := []
    asserts := []
    entry := 0
    layout := [] }

/-! ## Open behavioural obligations

The concrete run theorems (`addOrZero` on `some 7`/`none`, `subChecked` on an
underflow, `subOr` catching it) and the `Refines` realization are **not**
proved here. The fuel-indexed `runTask` is a well-founded recursion, and its
kernel reduction over a concrete fuel numeral is not available in the current
toolchain without `native_decide`, which this repository forbids. The
statements and witnesses are recorded in the decision record as open Z3/Z7
obligations; the executable semantics and the admission checks are in place.
-/

end Zjson.Theory.ZigSubset
