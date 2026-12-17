/-
The admitted and rejected kernel signature forms.

This module states the kernel denotation's own subset and supersedes, for
`denoteKernel` only, the extended denotation's limits text that places
`comptime` parameters and extern calls outside the denotation. The L3 and L5
limits remain their own records and are not edited.

Every row names the declaration that implements it, and every admitted row is
bound to a build-time `#guard` fixture in `Witness.lean` (K-F1 through K-F30,
plus the unnumbered prelude-resolution guard) in the same remote build that
compiles this module. A row whose check is not green does not remain here.
-/

import Zjson.JsonSurface.DenoteKernel.Simulation

namespace Zjson.JsonSurface.DenoteKernel

/-! ## Limits

Admitted, with the code anchor that implements the row:

1. `c_int` as a parameter, local, every function/entry return, and extern
   parameter/result:
   32 bits, value set `[0, 2^31 − 1]`, erased to `u32`. The value set is
   `Aty.admits` at `Aty.cIntMax`; the erasure is `Resolve.eraseTy`. Bound to
   K-F1. The signed range `[−2^31, 2^31 − 1]` for `c_int`, and a signed
   comparison over it, are admitted by `DenoteSigned`
   (`Zjson/JsonSurface/DenoteSigned/`), which erases `c_int` to `c_uint`
   before this denotation runs; this row states this denotation's own check.
2. `c_uint` as a parameter, local, entry/function return, and extern
   parameter/result: 32 bits, value set the whole unsigned 32-bit range, erased
   to `u32`. `Aty.admits`, `Resolve.eraseTy`.
3. `*Name` and `*const Name` for `Name` declared by a module-local
   `const Name = struct {…}` or `= extern struct {…}`: an opaque layout
   descriptor, erased to `*u8` or `*const u8`. `Aty.layout`,
   `Resolve.layoutNames`, `Resolve.eraseTy`. A value that carries a layout
   pointer is *tainted* (`Resolve.layoutTaint`): a direct layout local, a typed
   alias of one (`const q: *u8 = p;`, `@as(*u8, p)`, `@intCast(p)`), or any
   expression-argument conversion builtin applied to a tainted operand. No
   field projection, load, store, or pointer arithmetic is admitted on a
   tainted value; a tainted value may not be passed to a modelled call or
   assigned (`Resolve.checkExpr`, `Resolve.checkStmts`); an unannotated alias
   is rejected (`Resolve.letKLocal`, row 9); and a typed alias is admitted but
   stays tainted (row 26), so no access through it is admitted.
4. A `comptime` parameter of `bool`, `u8`, `u32`, `u64`, `usize`, `c_int`, or
   `c_uint`: elided — a specialisation input only, contributing no runtime
   parameter and no core command — and recorded in `KDenotation.comptime`.
   `Resolve.kernelParam`, `Resolve.kernelParams`.
5. A statement-root extern call: one boundary step that evaluates the
   arguments left to right, checks them with `Aty.listAdmits`, consults the
   oracle, checks the result with `Aty.admits`, and binds the result local
   under a `.decl` frame. The callee body is not modelled and the heap is
   unchanged. `Machine.externCall?`, `Machine.stepExternS`,
   `Simulation.stepExternS_heap`, `Simulation.externCall?_body_irrelevant`.
6. `extern fn` declaration without a body: recorded as an `ExternSig` and never
   resolved to a body. `Resolve.scanKernelExterns`.

Rejected, with the stable code and the failing span:

7. A `c_int` or `c_uint` literal outside its value set wherever the value
   enters such a slot: in `@as(c_int, …)` or an `@intCast` of one, as a whole
   `return` of a function returning that type, as the initializer of an
   explicitly typed `const`/`var`, as the value assigned to a typed local, and
   as an argument to an internal or extern call with a known parameter type.
   `D_ELAB` (`literalOutOfRange v .u32`) at the literal's own span.
   `Resolve.literalOf?` recovers the literal through nested `@as`/`@intCast`;
   `Resolve.checkLitFor`, `Resolve.checkLitAtTy`, `Resolve.checkCallArgs`; the
   whole-return, assignment, and typed-binding checks are in
   `Resolve.checkStmts` and `Resolve.letKLocal`.
8. Layout-pointer access `p.*`, `*p`, `p[i]`, `p.* = v`, `p[i] = v`,
   `p + i`, `p − i`, through a direct or tainted local: `D_TYPE`
   `"layout pointer access"` at the access expression span (for the prefix
   form, the unary `*p` span). `Resolve.checkExpr`, `Resolve.checkLValue`,
   `Resolve.layoutTaint`.
9. A layout pointer bound by an unannotated local, including any tainted
   initializer form (`const q = p;`, `const q = @as(*u8, p);`): `D_TYPE`
   `"layout pointer requires an annotation"` at the initializer span.
   `Resolve.letKLocal`, `Resolve.layoutTaint`.
10. A named pointee not declared by a module-local layout constant: `D_TYPE`
    `"undeclared layout"` at the pointee span. `Resolve.eraseTy`.
11. `*align(N) Name`: `D_TYPE` `"aligned pointer"` at the pointer type span.
    `Resolve.eraseTy`.
12. A named type in a value (non-pointee) position: `D_TYPE name` at the type
    span. `Resolve.eraseTy`.
13. A `comptime` parameter of any other type: `D_COMPTIME` at the parameter
    span. The marker is checked before the type is resolved.
    `Resolve.kernelParam`.
14. A runtime use of a `comptime` name: `D_COMPTIME` at the identifier span.
    `Resolve.checkExpr`, `Resolve.checkLValue`.
15. A `comptime` expression: `D_COMPTIME` at the expression span, by L5's
    resolver after the rewrite leaves it in place
    (`Zjson/JsonSurface/DenoteExt/Resolve.lean`).
16. An `extern fn` declaration with a body: `D_ITEM` at the `fn` span.
    `Resolve.scanKernelItems`.
17. An extern parameter outside the ABI type set: `D_TYPE` at the parameter
    type span. `Resolve.scanKernelExterns`.
18. An extern result outside the integer-scalar set (`bool`, pointers, slices,
    `void`, layout pointers): `D_TYPE` at the return type span.
    `Resolve.scanKernelExterns`.
19. An `extern fn` declaration with a `comptime` parameter: `D_COMPTIME` at
    the parameter span; a C ABI declaration has no specialisation input.
    `Resolve.scanKernelExterns`.
20. An extern call whose argument value or result is outside the ABI value set,
    or whose oracle has no answer: the boundary faults `.typeMismatch` — a
    model artifact, not C undefined behaviour. `Aty.admits`, `Aty.listAdmits`,
    `Machine.stepExternS`; bound to K-F16 and K-F30.
21. An extern call nested in an expression, to an unknown name, or at the
    wrong arity: `D_CALL` at the call span, by L5's resolver
    (`Zjson/JsonSurface/DenoteExt/Resolve.lean`). An extern call is never a
    forward call: each extern declaration's body-carrying stub is prepended to
    the rewritten item list (`Resolve.rewriteModule`), so a statement-root call
    to it always targets an earlier function, including when the extern item
    appears after its caller in the source. "Forward" applies to internal calls
    only. The unnumbered prelude-resolution guard in `Witness.lean` checks the
    extern-after-caller case.
22. A module whose only body-carrying functions would be the prepended extern
    stubs: `D_ITEM` `"module has no body-carrying function"` at the module
    span. `Resolve.denoteKernelPre`; bound to K-F17.
23. A tainted layout-pointer argument to a modelled (non-extern) call, or to a
    callee that is not a direct name: `D_TYPE`
    `"layout pointer escapes to a modelled call"` at the call span.
    `Resolve.checkExpr`, `Resolve.layoutTaint`. A statement-root call to a
    recorded extern remains admitted: the extern table is the only callee set
    that may receive a layout pointer.
24. A tainted layout-pointer value assigned to a local: `D_TYPE`
    `"layout pointer escapes through assignment"` at the assignment statement
    span. `Resolve.checkStmts`, `Resolve.layoutTaint`.
25. A kernel function whose erased return type is not the integer-scalar `Aty`
    set: `D_TYPE` `"kernel function result"` at the return-type span, for every
    body-carrying kernel function, not only the entry. `Resolve.kernelSig`.
26. A typed alias of a layout pointer (`const q: *u8 = p;`,
    `const q: *u8 = @as(*u8, p);`): admitted and marked tainted
    (`KLocal.tainted`), so a typed annotation no longer launders the pointer.
    Access through it is row 8, unannotated aliasing is row 9, a modelled-call
    argument is row 23, and an assignment is row 24.
    `Resolve.letKLocal`, `Resolve.layoutTaint`.
27. A negative `c_int` literal in a position `DenoteSigned` does not rewrite,
    where L5's resolver reaches the negation: a non-literal negation (`-x`), or
    a negative literal written into a slot whose type is syntactically known
    and is not `c_int`. These are rejected as a prefix `-` with `D_OPERATOR` at
    the unary span, never silently truncated
    (`Zjson/JsonSurface/DenoteExt/Resolve.lean`). A negative literal in an
    untracked position may fail an earlier L5 check with a different code and
    span instead: `@intCast(-1)` with no expected type is `D_ELAB` at the
    `@intCast` expression, and a negative literal inside an `if` expression is
    `D_EXPR` at the whole `if` expression, because L5 rejects the enclosing
    expression before it reaches the unary node. In a `c_int` slot
    `DenoteSigned` admits `-n` for `n ≤ 2^31` as the exact `u32` image
    `2^32 − n`; the slot check recovers a literal through nested
    `@as`/`@intCast` exactly as `Resolve.literalOf?` recovers it, so an
    out-of-range positive literal in a `c_int` slot is `D_ELAB` at the literal's
    own span even when it arrives through a conversion. This includes a call
    argument: the call table is a signature-only scan, so an earlier
    body-carrying `c_int` callee keeps its slot even when another body's
    argument is out of range. Bound to K-F28; the signed witnesses F1–F6,
    F27–F31, and F39–F41 cover the `c_int` slot rule and call arguments, and
    F47–F48 the two untracked-position spans above.

The check order is item scan, extern signature scan, per-function signature
scan, body check, rewrite, then `DenoteExt.denote`. A parameter's `comptime`
marker is checked before its type is resolved, so a `comptime` parameter of an
unsupported type reports `D_COMPTIME` at the parameter span rather than a type
error at the pointee. The body check runs over the kernel syntax before the
rewrite, so a rejected form never reaches L5's resolver.

A module whose only body-carrying functions would be the prepended extern stubs
is rejected: otherwise the stubs would make `getLast?` select an extern as the
entry. `Resolve.denoteKernelPre`.

Outside the model and not claimed:

- `c_int` scope. This denotation checks `c_int` on `[0, 2^31 − 1]` (row 1);
  the signed range `[−2^31, 2^31 − 1]` is admitted by `DenoteSigned`
  (`Zjson/JsonSurface/DenoteSigned/`), which erases `c_int` to `c_uint`
  before this denotation runs, so the machine sees the full erased 32-bit
  range. Its remaining limits: `+`, `-`, and `+=` stay this denotation's checked
  unsigned operations, so a computed negative faults rather than producing a
  negative value; non-literal negation `-x` stays `D_OPERATOR "-"`; a
  comparison mixing `c_int` with `c_uint`/`u32` stays the unsigned comparison;
  a comparison of two literals is not rewritten; and a value that reaches no
  literal check and no extern boundary is not re-checked. The signed range is
  `DenoteSigned`'s, not this denotation's.
- `c_int`/`c_uint` arithmetic semantics. Values are carried as `u32` and
  `add`/`sub`/`@as` are L5's unsigned operations. The value set is checked at
  the literal introductions of row 7, which reject before execution, at the
  extern boundary (row 20), and at call arguments with a known parameter type.
  An arithmetic result, a function return value, a comparison operand, and a
  literal in an unknown or erased context are not re-checked; a dynamic value
  outside the set is carried as its `u32` image.
- Layout identity at the boundary. `*Ctx` and `*Other` erase to the same
  `*u8`/`*const u8`, so `Aty.admits` cannot distinguish them; only the
  admitted access set is restricted.
- Extern bodies, the C ABI, `@sizeOf`/`@offsetOf` values, and any heap effect
  of a callee. The oracle is an arbitrary function and the simulation
  quantifies over all of them.
- Entry-parameter validity. The machine does not admit-check the harness's
  initial locals; that is a precondition on the caller.

The L3 entry point `Zjson.JsonSurface.Denote.denote` and the L5 entry point
`Zjson.JsonSurface.DenoteExt.denote` still reject exactly as their own
limits state; this module changes neither.
-/

end Zjson.JsonSurface.DenoteKernel
