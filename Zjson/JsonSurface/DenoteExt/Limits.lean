/-
The admitted and rejected forms of the extended denotation.

This module states the L5 pointer and call subset and supersedes, for
`DenoteExt.denote` only, the L3 limits text that places pointers and calls
outside the denotation. `Zjson.JsonSurface.Denote.Denote`'s own limits
remain the L3 record and are not edited.

Pointer forms admitted by resolution: `[*]T`, `[*]const T`, `*T`, and
`*const T` over the element types `u8`, `u32`, and `u64`, as parameters and in
local declarations. Pointer arithmetic `p + i`, `p - i` (many-item pointer,
`usize` index), loads `p[i]`, `p.*`, and stores `p[i] = v`, `p.* = v` through
non-const pointers are admitted when the store base is a local identifier of
that pointer type. An aligned pointer `*align(N) T` and any other element type
are `D_TYPE` at the type or element span. Scalar (`u8`, `u32`, `u64`, `usize`,
`bool`) parameters and local declarations remain admitted, as do the L3 slice
types in those positions. A return type is a scalar or `void`. `void` marks the
absent result and is admitted only in return position: `void` in a parameter or
local is `D_TYPE` at the type span. A value returned from a `void` function is
`D_STMT` at the return span, and `return;` stays `D_STMT`. A pointer or slice
return type is rejected: an admitted one fails the entry well-formedness check
(`D_NON_WF` at the function span), and an unadmitted element type is `D_TYPE`
at its span.

Bitwise `a | b` and left shift `a << b` are admitted when both operands have
the same unsigned type; no arithmetic widening is applied. `|` evaluates as
`Nat.lor`; `<<` shifts left, truncates to the type's width, and faults
`.overflow` when the shift count is at or above the width. `>>`, binary `&`,
`~`, and `*` are `D_OPERATOR` at the operator span. The compound assignment
`p.* += v` through a writable single-item pointer desugars to a checked `add`
of the dereference and `v`, stored back through the same pointer; no
compound-assignment statement exists. A `+=` whose target does not resolve
fails in target resolution first - an unbound name, an immutable binding, a
read-only target, or a non-store target - as `D_ELAB` at the target span; only
a resolvable non-dereference target (a mutable local, a writable slice element,
or a writable many-item pointer element) is `D_OPERATOR "+="` at the
assignment span. `@truncate`, `@bitCast`, and
`@ptrCast` remain `D_BUILTIN` at the builtin token.

Calls admitted: a call is executable only at a statement root - the whole
initializer of a `const`/`var`, the whole returned value, or the whole
expression statement - and only to a body-carrying function resolved earlier
in source order. The extended machine executes such a call with a call frame:
the callee's parameters are bound in a fresh environment, the caller's
environment and continuation are saved, and the returned value is bound as the
result local that the continuation observes. A call to a `void` function is
admitted only as a whole expression statement and pushes a void call frame
instead: falling off the callee's end resumes the caller without binding a
result. A `void` call in a binding, or as the value of a `return` in a
value-returning function, is `D_EXPR` (`void value`) at the call span. Recursion is unrepresentable in
the inline callee term and is rejected, as are forward calls, extern calls,
calls to unknown names, calls whose argument count differs from the callee's
parameter count, and nested calls: `D_CALL` at the call expression's span.
Extern signatures are recorded into the module's `externs` table
(`Denote.ExternDecl`) as their surface parameter and return syntax, checked
only for comptime parameters; they are not resolved to core types, and an
extern is never a call target.

The entry of a denoted module is the last body-carrying function in source
order; every body-carrying function is resolved, and earlier functions are
callable. Only the entry is well-formedness-checked (`EFunc.wf`); earlier
resolved functions are type-checked by resolution but not `EFunc.wf`-checked,
so the return-type rejection above applies to the entry alone. A module with
no body-carrying function denotes with no surface body and no entry.
-/

import Zjson.JsonSurface.DenoteExt.Denote
