/-
The admitted and rejected forms of the writer fragment.

This note covers the pinned `pushRec` body and its callers in
`kernel/json/zig/walk.zig` at Lean-LLVM `89250da` (see
`source-verification/pin.md`). It describes `Zjson.JsonSurface.DenoteExt`
only; the L3 entry point `Zjson.JsonSurface.Denote.denote` keeps its own
limits. Every admitted row is bound to a green `#guard` in `Writer/Fixture.lean`,
which this module imports.

Admitted, with anchors:

- `walk.zig:425-428, 453, 464` - a `void`-returning function whose body stores
  one packed word at a `usize` index and increments the count through a
  writable `*u64`, called from a value-returning function that passes its
  `*u64` count parameter through. The fixture (`writerSrc`) is exactly this
  body and caller shape; it denotes, runs to `.returned (.u64 2)`, stores
  `packedWord 2 10 11` at tape word 1, and advances the count cell from 1 to 2.
- `walk.zig:425` - `void` in return position resolves to the absent result type
  (`ret = none`). A call to it is admitted as a whole expression statement: it
  pushes a void call frame, runs the callee, and resumes the caller without
  binding a result.
- `walk.zig:426` - the indexed word store `rec[@intCast(count.*)] = ...` resolves
  to a pointer store through a writable many-item `u64` pointer, with the index
  coerced from `u64` to `usize`; `@intCast` at an expected type is already the
  L4 conversion.
- `walk.zig:426` - `|` and `<<` are admitted when both operands have the same
  unsigned type. `|` evaluates as `Nat.lor`; `<<` shifts left and truncates to
  the type's width, and a shift count at or above the width faults `.overflow`.
  The packed expression `tag | (start << 4) | (stop << 34)` evaluates to
  `188978561186`; the contract states that value as `packedWord 2 10 11`.
- `walk.zig:427` - `count.* += 1` desugars to a checked `add` of the
  dereference and the right operand, stored back through the same writable
  single-item pointer. No compound-assignment statement is introduced.
- `walk.zig:453, 464` - the caller establishes room with `count.* < 4`; the
  contract states that condition as `room 1 4`, and the four-word tape is the
  initial heap extent.

Rejected, with the stable code and the failing span:

- `walk.zig:511, 538, 553, 559` - `pushRec(rec, &count, ...)`: `&local` is
  `unsupportedOperator "&"` (`D_OPERATOR`) at the address-of span. `EEnv` has no
  local addresses, so the objectLoop caller shape is S4 work; the fixture caller
  passes its `*u64` parameter through instead (the `valueAtToken` shape at
  453/464).
- `c.tw.count`, `c.tw.rec` field access: `unsupportedExpr "field access"`
  (`D_EXPR`) at the field span; `&count`/`count` shadowing and struct fields are
  S4.
- A file-scope `const` (`TAG_OPEN_OBJECT` and friends) is recorded, not bound in
  the local environment, so reading it is an unbound name (`D_ELAB`); the
  fixture passes `tag` as a parameter.
- `void` in parameter or local position: `unsupportedType "void"` (`D_TYPE`) at
  the type span. A value returned from a `void` function is
  `unsupportedStmt "return value in a void function"` (`D_STMT`) at the return
  span; `return;` stays `unsupportedStmt "return without a value"` (`D_STMT`).
  A call to a `void` function outside statement-root position (in a binding,
  or as the value of a `return` in a value-returning function) is
  `unsupportedExpr "void value"` (`D_EXPR`) at the call span; a call nested in
  any expression position is `unsupportedCall` (`D_CALL`), as before.
- `>>`, binary `&`, `~`, and `*`: `unsupportedOperator` (`D_OPERATOR`) at the
  operator span. Only `|` and `<<` are added.
- `@truncate`, `@bitCast`, and `@ptrCast`: `unsupportedBuiltin` (`D_BUILTIN`) at
  the builtin token.
- Compound assignment resolves its target first, so an unbound name, an
  immutable binding (`immutableWrite`), a read-only target (`readonlyStore`),
  or a non-store target (`nonStoreTarget`) is `D_ELAB` at the target span. A
  resolvable non-dereference target - a mutable local, a writable slice
  element, or a writable many-item pointer element - reaches
  `unsupportedOperator "+="` (`D_OPERATOR`) at the assignment span.

The entry function - the last body-carrying function in source order - is the
only function checked with `EFunc.wf`. A `void` entry is permitted: `permits`
accepts a halt at the absent result type, and no value-returning outcome is
permitted there.
-/

import Zjson.JsonSurface.Writer.Fixture
