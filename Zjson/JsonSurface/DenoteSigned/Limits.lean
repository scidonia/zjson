/-
The signed subset and its remaining limits.

`DenoteSigned.denoteSigned` is the signed entry point. It rewrites `c_int` to
`c_uint` in every type position, rewrites an admitted negative literal to its
exact two's-complement `u32` image, and expands a comparison over tracked
`c_int` operands into the signed expansion of `SignedEval`; the kernel
denotation then runs unchanged on the rewritten module, and the signed
signature tables travel beside it in `SignedDenotation`.

The rewrite is additive: `DenoteKernel.denoteKernel` and `DenoteExt.denote` are
not edited, and an admitted positive-range program keeps its denote success and
its observable outcome.
-/

import Zjson.JsonSurface.DenoteSigned.SignedResolve

namespace Zjson.JsonSurface.DenoteSigned

/-! ## Limits

Admitted, with the declaration that implements the row:

1. A signed `c_int` literal in a tracked `c_int` position — a typed local
   initializer, a whole `c_int` return, an `@as`/`@intCast` slot, an assignment
   to a typed local, or an argument to a call with a known parameter type:
   non-negated `n` up to `2^31 - 1`, and `-n` up to `2^31`. `-n` becomes the
   exact `u32` literal `2^32 - n`; `-0` is `0`. A *tracked* position is one
   whose ABI slot the rewrite knows to be `c_int`; inside such a slot the
   literal is recovered through nested `@as`/`@intCast` exactly as the
   kernel's literal recovery (`Resolve.literalOf?`) recovers it, so over the
   kernel's recovered positive range the two agree: a positive literal the
   kernel rejects as out of range is rejected here too, `@intCast(2147483648)`
   and `@as(c_int, @intCast(2147483648))` are `D_ELAB`, while a negative
   literal the kernel rejects at that same slot is newly admitted here as its
   exact `u32` image, so `@intCast(-1)` in a `c_int` slot is admitted and
   becomes `@intCast(4294967295)` (F28). Outside a tracked slot the kernel's
   own rejection stands: `@intCast(-1)` with no expected type is `D_ELAB` at
   the whole `@intCast` expression, and a negative literal inside an `if`
   expression is `D_EXPR` at the whole `if` expression, because L5 rejects
   the enclosing expression before it reaches the unary node. The call table
   is the signature-only scan `signedCallCtx`, built from `signedFnSig?` and the
   extern types, so an out-of-range argument in one body cannot erase another
   callee's `c_int` slot: `g(2147483648)` and `g(@intCast(2147483648))` are
   `D_ELAB` at the literal span, and `g(-1)` is admitted as `g(4294967295)`.
   `SignedResolve.signedCheckLit`, `SignedResolve.signedNegLit`,
   `SignedResolve.litLeaf?`, `SignedResolve.signedCallCtx`;
   `Witness` F1–F6, F27–F31, F39–F41, and F45–F48.
2. A comparison `<`, `<=`, `>`, `>=` whose operands are both tracked `c_int`
   (or one tracked `c_int` and one literal): the whole `−2^31 .. 2^31−1` signed
   order via the sign-bit expansion. Each operand is rewritten at the `c_int`
   slot before the expansion, so `x < -1` is admitted with `-1` as its exact
   `u32` image and `x < 2147483648` is rejected as out of range. A literal
   operand outside the slot's value set gets the same `D_ELAB` as a literal
   initializer. A call result bound by an unannotated local is tracked through
   `callRetAty?` from the same signature-only call table, so `const x = g()`
   with a `c_int`-returning `g` makes `x < 0` signed; a module whose
   out-of-range argument is now rejected no longer loses that inference.
   `SignedEval.signedCmpSyn`, `SignedResolve.signedExpr`; bound to F7–F14,
   F32–F36, and F42–F43.
3. `==` and `!=` on two tracked `c_int` operands: the pattern comparison, which
   is the signed equality because the erasure is injective
   (`Order.u32ToSInt_injective`); bound to F14.
4. A negative `c_int` argument or result at the kernel extern boundary: the full
   erased 32-bit range is admitted, so a negative value crosses as its exact
   `u32` image. `SignedMachine.signedBoundary_iff`; bound to F15–F16.
5. The signed signature tables: `SignedDenotation.signedEntry` and
   `signedExterns` keep the original `c_int` slots, and the kernel's erased
   tables are their `eraseSignedAty` image (`SignedMachine.signedEntry_erases`,
   `SignedMachine.signedExterns_erase`). The tables are characterized by
   `SignedResolve.signedExternsOf_eq` (the kernel extern scan of the original
   module) and `SignedResolve.signedEntryOf_some` (the signature-only scan of a
   body-carrying function), so the `c_int` slots come from the original types.
   Both lemmas are definitional (`rfl`/direct construction); the substantive
   statements are the erasure identities above. Bound to F26, which carries an
   extern table.
6. A positive-range program: unchanged denote success and outcome, because the
   comparison expansion coincides with the unsigned comparison below `2^31`
   (`Order.sLtEnc_pos` … `sGeEnc_pos`) and the literal rule admits every value
   the kernel rule admits. Established, not asserted: F20 replays a positive
   arithmetic program, F37 replays the kernel layer's positive fixture through
   both denotations (same success, same `421` result, the entry's `c_int` slot
   kept), and F38 replays a positive-range comparison through both.

Remaining limits (not claimed):

- Signed arithmetic. `+`, `-`, and `+=` are L5's checked unsigned operations: a
  computed negative such as `0 - 1` faults `.underflow` rather than producing
  `-1`, and `(2^31−1) + 1` yields the `u32` pattern `0x80000000` (read as
  `−2^31`) without a signed-overflow trap. The signed reading of an arithmetic
  result is meaningful only when the unsigned operation did not fault; bound to
  F19.
- Non-literal negation. `-x` stays `D_OPERATOR "-"`; only a literal negation in
  a tracked `c_int` position is rewritten; bound to F24.
- Mixed comparisons. A `c_int` operand compared with a `c_uint`/`u32`/other
  operand is not rewritten and stays the unsigned comparison; C's
  usual-arithmetic conversions are not modelled; bound to F22.
- Untracked comparison operands. A `c_int`-typed operand the rewrite does not
  track keeps the kernel's unsigned comparison: an arithmetic expression such
  as `x + 0`, or a call result not bound to a local, is not a tracked `c_int`
  operand. With `x = 0xFFFFFFFF`, `if (x + 0 < 0)` returns `0` (unsigned)
  while `if (x < 0)` returns `1` (signed); bound to F44 and F7.
- Both-literal comparisons. A comparison whose two operands are both syntactic
  integer literals (a bare or negated literal, not a conversion) is not
  rewritten; L5 keeps rejecting it (for a negated literal, `D_OPERATOR`); bound
  to F23. A literal that reaches an operand through a tracked `c_int`
  conversion is not one of these: `@as(c_int, -1) < 5` is rewritten and is the
  signed comparison `-1 < 5`; bound to F49.
- A layout constant named `c_int` or `c_uint`. The rewrite renames pointer
  pointees, and the erasure classifies a layout by its name, so a program
  declaring such a const is outside the signed subset: `signedModule` rejects
  it at the declaration (`D_ITEM`, `shadowLayoutSpan?`) instead of rewriting
  it through; bound to F50.
- Other signed spellings. `i32`, `i8`, `i64`, and the width-shaped signed
  integers stay `D_TYPE "signed integer"`; only `Ty.prim "c_int"` is signed.
- `c_uint` is unchanged: the full 32-bit unsigned range, unsigned comparisons.
- Layout identity at the boundary (`*Ctx` and `*Other` erase to the same
  `*u8`), extern bodies, the C ABI, `@sizeOf`/`@offsetOf` values, pointer or
  slice-of-`c_int`, `comptime` values, entry-parameter validity, and every
  unrelated non-claim of the kernel limits note are unchanged.
- The signed comparison is an expansion over the erased operands, so the
  denoted core body differs from the kernel layer's unsigned comparison; the
  claim is semantic equality on the admitted range (`Order` specs and the
  witnessed outcomes), not byte-identical bodies.
- The full-module predicate `HasNoCIntTy` and its theorem
  `signedModule_no_cInt` are not proved: the evidence that no `c_int` survives
  the rewrite is the type-level pair `signedTy_no_cInt`/`signedTy_fixes`
  together with the walker's expression invariants `signedExpr_negLit`,
  `signedExpr_intCastLit`, `signedExpr_cmpLitRight`,
  `signedExpr_cmpLitLeft`, and
  `signedExpr_signedCmp`, not an induction over the whole twenty-function
  module walker. The kernel corollaries `kernelEntrySig_not_cInt` and
  `kernelExterns_not_cInt` are therefore proved from the signature-level scan
  commutation and the erasure identity (`signedEntry_erases`,
  `signedExterns_erase`), not from that full-module predicate.

`DenoteKernel.denoteKernel` and `DenoteExt.denote` are not edited; an admitted
program's kernel behaviour is the behaviour of the rewritten module.
-/

end Zjson.JsonSurface.DenoteSigned
