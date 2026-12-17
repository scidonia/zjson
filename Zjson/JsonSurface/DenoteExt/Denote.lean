/-
The extended denotation and its limits note.

`DenoteExt.denote` is defined beside its resolver in `DenoteExt/Resolve.lean`;
this module is the owned documentation surface for the extended denotation.
The L3 module `Zjson.JsonSurface.Denote.Denote` states that pointers and
executable calls are outside `Denote.denote`; that text remains true of the L3
entry point and is not edited. The note below is the extension's own record.
-/

import Zjson.JsonSurface.DenoteExt.Resolve

namespace Zjson.JsonSurface.DenoteExt

/-! ## Limits

`DenoteExt.denote` admits substantially more than `Denote.denote`, and less
than a full Zig subset.

Admitted:

- pointer types `[*]T`, `[*]const T`, `*T`, and `*const T` over `u8`, `u32`,
  and `u64` as function parameters and in local declarations;
- parameter types and local declaration types that are scalar (`u8`, `u32`,
  `u64`, `usize`, `bool`) or one of the L3 slice types, alongside the pointer
  types above; a return type must be scalar, or `void`, which marks the absence
  of a result (see the return rows below);
- pointer arithmetic `p + i` and `p - i` on a many-item pointer at a `usize`
  index, and pointer loads `p[i]` and `p.*`;
- pointer stores `p[i] = v` through a writable many-item pointer and
  `p.* = v` through a writable single-item pointer, where the store base is a
  local identifier of that pointer type (an arbitrary pointer expression is
  not a store target: `nonStoreTarget`, `D_ELAB`);
- bitwise `a | b` and left shift `a << b` when both operands have the same
  unsigned type. `|` is `Nat.lor`; `<<` truncates to the type's width and
  faults `.overflow` when the shift count is at or above the width. `>>`,
  binary `&`, `~`, and `*` are not admitted;
- the compound assignment `p.* += v` through a writable single-item pointer,
  which resolves to a checked `add` of the dereference and `v` stored back
  through the same pointer. Every other `+=` target is not admitted;
- statement-root calls: the whole initializer of `const`/`var`, the whole
  value of `return`, or the whole expression statement. A call resolves to
  the extended machine's call statement, which binds the result local and runs
  the continuation under a call frame. Callees are the body-carrying functions
  resolved before the caller in source order; every function is resolved, and
  the entry is the last one. A call to a `void` function is admitted only as a
  whole expression statement: it pushes a void call frame, and falling off the
  callee's end resumes the caller without binding a result.

Rejected, with the stable code and the failing span:

- pointer stores and dereference stores through a const pointer:
  `readonlyStore` (`D_ELAB`), and a non-pointer or non-addressable store
  target: `nonStoreTarget` (`D_ELAB`);
- aligned pointers `*align(N) T`, pointer elements other than `u8`/`u32`/`u64`
  (including `bool`, signed and other-width integers, arrays, vectors, slices,
  and pointers): `unsupportedType` (`D_TYPE`);
- pointer and slice return types: a return type that resolves to a pointer or
  to a slice fails the entry well-formedness check (`D_NON_WF` at the
  function span), while an unadmitted element type is `D_TYPE` at its span;
- self-calls, forward calls, calls to externs, calls to unknown names, calls
  whose argument count differs from the callee's parameter count, and nested
  calls inside an argument or any other expression position:
  `unsupportedCall` (`D_CALL`);
- `void` in parameter or local position: `unsupportedType "void"` (`D_TYPE`)
  at the type span. A call to a `void` function in a binding, or as the value
  of a `return` in a value-returning function, is `unsupportedExpr "void
  value"` (`D_EXPR`) at the call span; a value returned from a `void` function
  is `unsupportedStmt "return value in a void function"` (`D_STMT`) at the
  return span, which takes precedence; `return;` remains `D_STMT`;
- `>>`, binary `&`, `~`, and `*`: `unsupportedOperator` (`D_OPERATOR`) at the
  operator span. A compound assignment resolves its target first: an unbound
  name, an immutable binding, a read-only target, or a non-store target is
  `D_ELAB` at that target's span; a resolvable non-dereference target is
  `unsupportedOperator "+="` (`D_OPERATOR`) at the assignment span.

Only the entry function — the last body-carrying function in source order —
is well-formedness-checked. Functions resolved before it are resolved, and
resolution type-checks their expressions and statements, but they are not
`EFunc.wf`-checked: the scalar-or-`void` return requirement above is enforced
for the entry alone.

The L3 entry point `Zjson.JsonSurface.Denote.denote` still rejects pointer
types and executable calls exactly as its own `## Limits` states; this module
does not change that text or that function.
-/

end Zjson.JsonSurface.DenoteExt
