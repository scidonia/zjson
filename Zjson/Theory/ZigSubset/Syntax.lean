/-
The admitted Zig subset: types, values, expressions, statements, functions, the
extern declarations, the comptime checks, and the decidable static contract.

This is the syntax Z0 gives a meaning to. It is deliberately a core syntax: a
source parser and elaborator produce it in Z3/Z7, and the surface spans are
carried only where the runtime rules need them. The admitted forms are the ones
the Python fast path uses, counted in
`docs/planning/z0-zig-subset-semantics.md`:

* scalars (`bool`, unsigned and signed integers, `f64` as a bit pattern),
  pointers, slices, arrays, optionals, finite error sets and error unions,
  structs (plain and extern), enums with a backing integer, and function
  pointers;
* binary and unary operators, casts, indexing, length, subslicing, field
  access, optional unwrap, `orelse`, `catch`, `try`, `switch` and `if`
  expressions, first-order and extern calls, and the layout builtins used at
  comptime plus `@ctz`;
* `const`/`var`, assignment, slice and field stores, blocks, `if`/`else`,
  `while` with a continue expression, slice-for loops (`for (iter) |x| body`),
  `break`/`continue`, `return`,
  `try` statements, `switch` statements, `defer`/`errdefer`, expression
  statements, and comptime checks.

Fixed-array `@splat`, scalar pointer-field reads/writes, optional pointers,
one-level plain-struct field reads/writes, and representable pointer-valued
field reads/writes through a layout-table offset are admitted. The runtime
field helpers use the supplied `Program.layout` for that one-level plain-struct
field access; an `extern struct` declaration's layout with modeled leaf fields
is derived from source fields by `externLayoutEntry?`. Unsupported
and named here rather than approximated: Zig
`union(enum)`, SIMD forms outside the admitted lane-wise vector subset
(indexed vector-pointer loads, vector memory stores, vector reductions other
than `@reduce(.Or, …)` on unsigned vectors, vector arithmetic, vector `@clz`, and
`@bitCast` other than a boolean vector to a same-width unsigned integer),
floating-point arithmetic and formatting
(only the bit pattern is carried), arbitrary-precision integers, `std.*`
semantics, `@import`, `@extern`, `@ptrFromInt` and other
unmodeled address conversions, `anytype`/comptime type generics and
reflection, volatile access, general multi-threaded atomic synchronization,
threads, async, inline assembly, `unreachable`/`@panic`, and the in-memory
layout of nested aggregates or extern aggregates with fields lacking modeled
sizes/alignments. Function `callconv(.c)` and `@export` declarations are
represented as ABI/export metadata with c-ABI checks; the machine C ABI and
linker lowering remain external. The fast path's `union(enum)` count is
zero; its tagged nodes are a `struct` with an `enum` tag field, which this
syntax admits.

The type checker is conservative: a program accepted by `Program.wf` is
well-typed under the rules below, but the checker is not proved complete and
does not model the Zig compiler. `Ty.wf` and the expression/statement rules are
the interface Z3/Z7 elaborate into, not a reimplementation of the compiler.
-/

import Zjson.Core.Basic

namespace Zjson.Theory.ZigSubset

/-- A key lookup on a list of pairs, list first. -/
def lookupPair? {α β : Type} [BEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookupPair? rest x

abbrev Span := Zjson.Core.Span
abbrev LocalId := Zjson.Core.LocalId
abbrev Mutability := Zjson.Core.Mutability

instance : BEq Span where
  beq a b := a.start == b.start && a.stop == b.stop

/-! ## Error sets -/

/-- A finite Zig error set. Zig spells it `error{A, B}`; the union operator is
`error{A} || error{B}`. -/
abbrev ErrorSet := List Nat

namespace ErrorSet

def contains (s : ErrorSet) (e : Nat) : Bool := List.contains s e

def union (a b : ErrorSet) : ErrorSet :=
  a ++ b.filter (fun e => !a.contains e)

/-- Set inclusion, used by `try` propagation and `catch` typing. -/
def subset (a b : ErrorSet) : Bool := a.all (fun e => b.contains e)

end ErrorSet

/-! ## Types -/

/-- The admitted source types. `int signed bits` is a fixed-width integer;
`usize`/`isize` and the C integer spellings are abbreviations on the pinned
x86-64 target. A `slice`'s length is a byte length; the element type says how
many bytes one logical element occupies. `strct` carries its declaration-order
fields; `enumTy` carries each variant's explicit value. -/
inductive Ty where
  | unit
  | bool
  | int (signed : Bool) (bits : Nat)
  | f64
  /-- `anyopaque`: a value of unknown size. Only pointers to it are useful. -/
  | opaque
  | slice (isConst : Bool) (elem : Ty)
  | manyPtr (isConst : Bool) (elem : Ty)
  /-- A NUL-terminated many-item pointer, `[*:0]T`. -/
  | sentinelPtr (isConst : Bool) (elem : Ty)
  | ptr (isConst : Bool) (elem : Ty)
  | optional (elem : Ty)
  | errorUnion (errs : ErrorSet) (ok : Ty)
  | array (n : Nat) (elem : Ty)
  | vector (lanes : Nat) (elem : Ty)
  | strct (name : String) (isExtern : Bool) (fields : List (String × Ty))
  | enumTy (name : String) (backing : Ty) (variants : List (String × Nat))
  | fnPtr (params : List Ty) (ret : Ty) (cCall : Bool)
deriving Repr

namespace Ty

/-- The pinned `usize`: an unsigned 64-bit integer. -/
abbrev usize : Ty := .int false 64

/-- The pinned `isize`: a signed 64-bit integer. -/
abbrev isize : Ty := .int true 64

abbrev u8 : Ty := .int false 8
abbrev u16 : Ty := .int false 16
abbrev u32 : Ty := .int false 32
abbrev u64 : Ty := .int false 64
abbrev i8 : Ty := .int true 8
abbrev i16 : Ty := .int true 16
abbrev i32 : Ty := .int true 32
abbrev i64 : Ty := .int true 64
abbrev cInt : Ty := .int true 32
abbrev cUint : Ty := .int false 32
abbrev cLong : Ty := .int true 64
abbrev cUlong : Ty := .int false 64
abbrev cLongLong : Ty := .int true 64
abbrev cUlongLong : Ty := .int false 64
abbrev cChar : Ty := .int false 8

/-- The bit width of a type. Aggregates and pointers on the pinned target are
64 bits; a slice is a pointer and a length, 128 bits. `strct` has no width
until a layout fact supplies one, so it reports `0`. -/
def bits : Ty → Nat
  | .unit => 0
  | .bool => 1
  | .int _ b => b
  | .f64 => 64
  | .opaque => 0
  | .slice _ _ => 128
  | .manyPtr _ _ => 64
  | .sentinelPtr _ _ => 64
  | .ptr _ _ => 64
  | .optional e => e.bits + 1
  | .errorUnion _ ok => ok.bits + 1
  | .array n e => n * e.bits
  | .vector n e => n * e.bits
  | .strct _ _ _ => 0
  | .enumTy _ b _ => b.bits
  | .fnPtr _ _ _ => 64

/-- The byte size of a type when the subset models its layout. `strct` and
bare `errorUnion` have no modeled byte size: aggregate layout is a
`LayoutTable` fact, and error-union memory is outside the subset except the
packed optional-error-set cell `?Fail`, which occupies an eight-byte slot.
`opaque` has no size. -/
def byteSize? : Ty → Option Nat
  | .unit => some 0
  | .bool => some 1
  | .int _ b => some ((b + 7) / 8)
  | .f64 => some 8
  | .opaque => none
  | .slice _ _ => some 16
  | .manyPtr _ _ => some 8
  | .sentinelPtr _ _ => some 8
  | .ptr _ _ => some 8
  | .optional e =>
      match e with
      | .ptr _ _ | .manyPtr _ _ | .sentinelPtr _ _ | .fnPtr _ _ _ => some 8
      | .errorUnion _ _ => some 8
      | _ => e.byteSize?.map (fun s => s + 1)
  | .errorUnion _ _ => none
  | .array n e => e.byteSize?.map (fun s => n * s)
  | .vector n e => if e.bits = 0 then none else some ((n * e.bits + 7) / 8)
  | .strct _ _ _ => none
  | .enumTy _ b _ => b.byteSize?
  | .fnPtr _ _ _ => some 8

/-- The natural alignment of a type when modeled. Aggregates report `none`;
their alignment is a layout fact. -/
def alignOf? : Ty → Option Nat
  | .unit => some 1
  | .bool => some 1
  | .int _ b => some (if b ≤ 8 then 1 else if b ≤ 16 then 2 else if b ≤ 32 then 4 else 8)
  | .f64 => some 8
  | .opaque => none
  | .slice _ _ => some 8
  | .manyPtr _ _ => some 8
  | .sentinelPtr _ _ => some 8
  | .ptr _ _ => some 8
  | .optional e => e.alignOf?
  | .errorUnion _ _ => none
  | .array _ e => e.alignOf?
  | .vector _ e => e.alignOf?
  | .strct _ _ _ => none
  | .enumTy _ b _ => b.alignOf?
  | .fnPtr _ _ _ => some 8

/-- The largest unsigned bit pattern representable at a fixed width. -/
def maxValue? : Ty → Option Nat
  | .bool => some 1
  | .int _ b => some (2 ^ b - 1)
  | .enumTy _ b _ => b.maxValue?
  | _ => none

/-- Whether an element type can be filled or copied as bytes: only scalar
`bool` and integer types with a positive byte width are admitted. -/
def copyElemOK (t : Ty) : Bool :=
  match t with
  | .bool => true
  | .int _ b => decide (0 < (b + 7) / 8)
  | _ => false

def isInt : Ty → Bool
  | .int _ _ => true
  | _ => false

def isUnsigned : Ty → Bool
  | .int false _ => true
  | _ => false

/-- The result type of scalar `@clz` at an unsigned operand type: the minimum
unsigned width that holds the operand's bit count. -/
def clzResult? : Ty → Option Ty
  | .int false w =>
      if decide (0 < w ∧ w ≤ 64) then
        some (.int false (Nat.log2 w + 1))
      else none
  | _ => none

def isSlice : Ty → Bool
  | .slice _ _ => true
  | _ => false

def isPointer : Ty → Bool
  | .manyPtr _ _ | .sentinelPtr _ _ | .ptr _ _ | .fnPtr _ _ _ => true
  | _ => false

/-- The pointee element type of pointer addition must be an unsigned integer
whose byte width the descriptor model can carry (`u8`, `u32`, or `u64`). -/
def elemAddOK : Ty → Bool
  | .int false 8 | .int false 32 | .int false 64 => true
  | _ => false

/-- Pointer addition is admitted only for many-item pointers to scalar
unsigned pointees. -/
def ptrAddOK : Ty → Bool
  | .manyPtr _ e | .sentinelPtr _ e => elemAddOK e
  | _ => false

def isManyPtr : Ty → Bool
  | .manyPtr _ _ | .sentinelPtr _ _ => true
  | _ => false

def isOptional : Ty → Bool
  | .optional _ => true
  | _ => false

def isErrorUnion : Ty → Bool
  | .errorUnion _ _ => true
  | _ => false

def isEnum : Ty → Bool
  | .enumTy _ _ _ => true
  | _ => false

def isAggregate : Ty → Bool
  | .strct _ _ _ | .array _ _ => true
  | _ => false

def ptrElem? : Ty → Option Ty
  | .manyPtr _ e | .sentinelPtr _ e | .ptr _ e => some e
  | _ => none

def sliceElem? : Ty → Option Ty
  | .slice _ e => some e
  | _ => none

/-- The element type of a slice, many-pointer, or fixed array. -/
def indexElem? : Ty → Option Ty
  | .slice _ e | .manyPtr _ e | .sentinelPtr _ e | .array _ e => some e
  | _ => none

/-- The element type a `.len` is measured in. -/
def lenElem? : Ty → Option Ty
  | .slice _ e | .array _ e => some e
  | _ => none

def structFields? : Ty → Option (List (String × Ty))
  | .strct _ _ fs => some fs
  | _ => none

def fieldType? (t : Ty) (f : String) : Option Ty :=
  (t.structFields?).bind (fun fs => lookupPair? fs f)

def enumVariants? : Ty → Option (List (String × Nat))
  | .enumTy _ _ vs => some vs
  | _ => none

def hasVariant (t : Ty) (v : String) : Bool :=
  match t.enumVariants? with
  | some vs => vs.any (fun (n, _) => n == v)
  | none => false

/-- Whether a type may cross the modeled C ABI boundary: scalars, fixed-width
integers up to 64 bits, pointers, optional pointers, and function pointers.
Slices, aggregates, error unions, vectors, arrays, and opaque types are
refused. -/
def cAbiOK : Ty → Bool
  | .unit | .bool | .f64 => true
  | .int _ b => decide (b ≤ 64)
  | .manyPtr _ _ | .sentinelPtr _ _ | .ptr _ _ | .fnPtr _ _ _ => true
  | .optional e =>
      match e with
      | .ptr _ _ | .manyPtr _ _ | .sentinelPtr _ _ => true
      | _ => false
  | .opaque | .slice _ _ | .errorUnion _ _ | .array _ _ | .vector _ _
  | .strct _ _ _ | .enumTy _ _ _ => false

/-- Conservative well-formedness of the admitted types. -/
def wf : Ty → Bool
  | .unit | .bool | .f64 | .opaque => true
  | .int _ b => decide (0 < b ∧ b ≤ 64)
  | .slice _ e => e.wf
  | .manyPtr _ e => e.wf
  | .sentinelPtr _ e => e.wf
  | .ptr _ e => e.wf
  | .optional e => e.wf
  | .errorUnion errs ok => (!errs.isEmpty) && ok.wf
  | .array _ e => e.wf
  | .vector n e => decide (0 < n ∧ 0 < e.bits) && e.wf
  | .strct _ _ _ => true
  | .enumTy _ b vs => b.isInt && (!vs.isEmpty)
  | .fnPtr _ _ _ => true

/-- The core type that gives a pointer descriptor its byte width. Only byte
widths the model's `Core.Ty` can express are mapped. -/
def toCoreTy? : Ty → Option Zjson.Core.Ty
  | .bool => some .bool
  | .int _ 8 => some .u8
  | .int _ 32 => some .u32
  | .int _ 64 => some .u64
  | .f64 => some .u64
  | .ptr _ _ => some (.ptr false .u8)
  | .manyPtr _ _ => some (.manyPtr false .u8)
  | .sentinelPtr _ _ => some (.manyPtr false .u8)
  | .optional e =>
      match e with
      | .ptr _ _ => some (.ptr false .u8)
      | .manyPtr _ _ | .sentinelPtr _ _ => some (.manyPtr false .u8)
      | .errorUnion _ _ => some .u64
      | _ => none
  | .slice _ _ => some .sliceConstU8
  | _ => none

end Ty

mutual
/-- Transparent structural equality on types. -/
def tyEqD : Ty → Ty → Bool
  | .unit, .unit => true
  | .bool, .bool => true
  | .f64, .f64 => true
  | .opaque, .opaque => true
  | .int s1 b1, .int s2 b2 => decide (s1 = s2 ∧ b1 = b2)
  | .slice c1 t1, .slice c2 t2 => decide (c1 = c2) && tyEqD t1 t2
  | .manyPtr c1 t1, .manyPtr c2 t2 => decide (c1 = c2) && tyEqD t1 t2
  | .sentinelPtr c1 t1, .sentinelPtr c2 t2 => decide (c1 = c2) && tyEqD t1 t2
  | .ptr c1 t1, .ptr c2 t2 => decide (c1 = c2) && tyEqD t1 t2
  | .optional t1, .optional t2 => tyEqD t1 t2
  | .errorUnion es1 t1, .errorUnion es2 t2 => decide (es1 = es2) && tyEqD t1 t2
  | .array k1 t1, .array k2 t2 => decide (k1 = k2) && tyEqD t1 t2
  | .vector n1 t1, .vector n2 t2 => decide (n1 = n2) && tyEqD t1 t2
  | .strct nm1 ex1 fs1, .strct nm2 ex2 fs2 => decide (nm1 = nm2 ∧ ex1 = ex2) && fieldEqD fs1 fs2
  | .enumTy nm1 b1 vs1, .enumTy nm2 b2 vs2 => decide (nm1 = nm2 ∧ vs1 = vs2) && tyEqD b1 b2
  | .fnPtr ps1 r1 c1, .fnPtr ps2 r2 c2 => decide (c1 = c2) && tyListEqD ps1 ps2 && tyEqD r1 r2
  | _, _ => false
/-- Transparent equality on struct field lists. -/
def fieldEqD : List (String × Ty) → List (String × Ty) → Bool
  | [], [] => true
  | (nm1, t1) :: r1, (nm2, t2) :: r2 => decide (nm1 = nm2) && tyEqD t1 t2 && fieldEqD r1 r2
  | _, _ => false
/-- Transparent equality on type lists. -/
def tyListEqD : List Ty → List Ty → Bool
  | [], [] => true
  | t1 :: r1, t2 :: r2 => tyEqD t1 t2 && tyListEqD r1 r2
  | _, _ => false
end

mutual
private theorem tyEqD_sound : (a b : Ty) → tyEqD a b = true → a = b
  | .unit, b, h => by cases b <;> simp [tyEqD] at h <;> rfl
  | .bool, b, h => by cases b <;> simp [tyEqD] at h <;> rfl
  | .f64, b, h => by cases b <;> simp [tyEqD] at h <;> rfl
  | .opaque, b, h => by cases b <;> simp [tyEqD] at h <;> rfl
  | .int s1 b1, b, h => by
      cases b with
      | int s2 b2 =>
          simp only [tyEqD, decide_eq_true_eq] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
      | _ => simp [tyEqD] at h
  | .slice c1 t1, b, h => by
      cases b with
      | slice c2 t2 =>
          simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨rfl, ht⟩
          rw [tyEqD_sound t1 t2 ht]
      | _ => simp [tyEqD] at h
  | .manyPtr c1 t1, b, h => by
      cases b with
      | manyPtr c2 t2 =>
          simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨rfl, ht⟩
          rw [tyEqD_sound t1 t2 ht]
      | _ => simp [tyEqD] at h
  | .sentinelPtr c1 t1, b, h => by
      cases b with
      | sentinelPtr c2 t2 =>
          simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨rfl, ht⟩
          rw [tyEqD_sound t1 t2 ht]
      | _ => simp [tyEqD] at h
  | .ptr c1 t1, b, h => by
      cases b with
      | ptr c2 t2 =>
          simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨rfl, ht⟩
          rw [tyEqD_sound t1 t2 ht]
      | _ => simp [tyEqD] at h
  | .optional t1, b, h => by
      cases b with
      | optional t2 =>
          simp only [tyEqD] at h
          rw [tyEqD_sound t1 t2 h]
      | _ => simp [tyEqD] at h
  | .errorUnion es1 t1, b, h => by
      cases b with
      | errorUnion es2 t2 =>
          simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨rfl, ht⟩
          rw [tyEqD_sound t1 t2 ht]
      | _ => simp [tyEqD] at h
  | .array k1 t1, b, h => by
      cases b with
      | array k2 t2 =>
          simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨rfl, ht⟩
          rw [tyEqD_sound t1 t2 ht]
      | _ => simp [tyEqD] at h
  | .vector n1 t1, b, h => by
      cases b with
      | vector n2 t2 =>
          simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨rfl, ht⟩
          rw [tyEqD_sound t1 t2 ht]
      | _ => simp [tyEqD] at h
  | .strct nm1 ex1 fs1, b, h => by
      cases b with
      | strct nm2 ex2 fs2 =>
          simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨rfl, rfl⟩, hfs⟩
          rw [fieldEqD_sound fs1 fs2 hfs]
      | _ => simp [tyEqD] at h
  | .enumTy nm1 b1 vs1, b, h => by
      cases b with
      | enumTy nm2 b2 vs2 =>
          simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨rfl, rfl⟩, hb⟩
          rw [tyEqD_sound b1 b2 hb]
      | _ => simp [tyEqD] at h
  | .fnPtr ps1 r1 c1, b, h => by
      cases b with
      | fnPtr ps2 r2 c2 =>
          simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨rfl, hps⟩, hr⟩
          rw [tyListEqD_sound ps1 ps2 hps, tyEqD_sound r1 r2 hr]
      | _ => simp [tyEqD] at h

private theorem fieldEqD_sound : (xs ys : List (String × Ty)) →
    fieldEqD xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> simp [fieldEqD] at h <;> rfl
  | (nm1, t1) :: r1, ys, h => by
      cases ys with
      | nil => simp [fieldEqD] at h
      | cons q ys' =>
          cases q with
          | mk nm2 t2 =>
              simp only [fieldEqD, Bool.and_eq_true, decide_eq_true_eq] at h
              rcases h with ⟨⟨rfl, ht⟩, hrest⟩
              rw [tyEqD_sound t1 t2 ht, fieldEqD_sound r1 ys' hrest]

private theorem tyListEqD_sound : (xs ys : List Ty) →
    tyListEqD xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> simp [tyListEqD] at h <;> rfl
  | t1 :: r1, ys, h => by
      cases ys with
      | nil => simp [tyListEqD] at h
      | cons t2 r2 =>
          simp only [tyListEqD, Bool.and_eq_true] at h
          rcases h with ⟨ht, hrest⟩
          rw [tyEqD_sound t1 t2 ht, tyListEqD_sound r1 r2 hrest]
end

mutual
private theorem tyEqD_refl : (a : Ty) → tyEqD a a = true
  | .unit => rfl
  | .bool => rfl
  | .int s b => by simp [tyEqD]
  | .f64 => rfl
  | .opaque => rfl
  | .slice c t => by simp [tyEqD, tyEqD_refl t]
  | .manyPtr c t => by simp [tyEqD, tyEqD_refl t]
  | .sentinelPtr c t => by simp [tyEqD, tyEqD_refl t]
  | .ptr c t => by simp [tyEqD, tyEqD_refl t]
  | .optional t => by simp [tyEqD, tyEqD_refl t]
  | .errorUnion es t => by simp [tyEqD, tyEqD_refl t]
  | .array k t => by simp [tyEqD, tyEqD_refl t]
  | .vector n t => by simp [tyEqD, tyEqD_refl t]
  | .strct nm ex fs => by simp [tyEqD, fieldEqD_refl fs]
  | .enumTy nm b vs => by simp [tyEqD, tyEqD_refl b]
  | .fnPtr ps r c => by simp [tyEqD, tyListEqD_refl ps, tyEqD_refl r]

private theorem fieldEqD_refl : (fs : List (String × Ty)) →
    fieldEqD fs fs = true
  | [] => rfl
  | (nm, t) :: rest => by simp [fieldEqD, tyEqD_refl t, fieldEqD_refl rest]

private theorem tyListEqD_refl : (ts : List Ty) → tyListEqD ts ts = true
  | [] => rfl
  | t :: rest => by simp [tyListEqD, tyEqD_refl t, tyListEqD_refl rest]
end

/-- Transparent structural equality on types. -/
def Ty.eq (a b : Ty) : Bool := tyEqD a b

/-- Equality of types is sound. -/
theorem Ty.eq_sound {a b : Ty} (h : Ty.eq a b = true) : a = b :=
  tyEqD_sound a b h

/-- Equality of types is reflexive. -/
theorem Ty.eq_refl (a : Ty) : Ty.eq a a = true :=
  tyEqD_refl a

/-- Type equality holds exactly on equal types. -/
theorem Ty.eq_iff (a b : Ty) : Ty.eq a b = true ↔ a = b :=
  ⟨Ty.eq_sound, fun h => by subst h; exact Ty.eq_refl a⟩

instance : BEq Ty := ⟨Ty.eq⟩

/-- A vector type is well formed exactly when it has a positive lane count,
a positive-width element type, and a well-formed element type. -/
theorem Ty.vector_wf_iff (n : Nat) (e : Ty) :
    (Ty.vector n e).wf = true ↔ 0 < n ∧ 0 < e.bits ∧ e.wf = true := by
  simp only [Ty.wf, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- Vector type equality is exactly lane-count and element-type equality. -/
theorem Ty.vector_eq_iff (n1 n2 : Nat) (e1 e2 : Ty) :
    (Ty.vector n1 e1 == Ty.vector n2 e2) = true ↔ n1 = n2 ∧ e1 = e2 := by
  change tyEqD (.vector n1 e1) (.vector n2 e2) = true ↔ n1 = n2 ∧ e1 = e2
  constructor
  · intro h
    simp only [tyEqD, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, tyEqD_sound e1 e2 h.2⟩
  · rintro ⟨rfl, rfl⟩
    simp [tyEqD, tyEqD_refl]

/-! ## Layout facts -/

/-- The externally supplied layout of one aggregate: its byte size and the
byte offset of each field. For plain structs this is the extern/C ABI
boundary; an `extern struct` whose leaf fields all have modeled sizes and
alignments is derived from its source declaration by `externLayoutEntry?`. -/
structure LayoutEntry where
  size : Nat
  offsets : List (String × Nat)
deriving Repr, DecidableEq

/-- A finite table of aggregate layout facts, keyed by struct name. -/
abbrev LayoutTable := List (String × LayoutEntry)

namespace LayoutTable

def lookup (lt : LayoutTable) (name : String) : Option LayoutEntry :=
  lookupPair? lt name

end LayoutTable

/-- The C layout of an `extern struct` declaration from its field list: each
field starts at the next multiple of its natural alignment, the aggregate
alignment is the largest field alignment, and the total size is rounded up to
that alignment. Fields without a modeled size or alignment (nested aggregates
and `opaque`) have no derived layout. -/
def externLayoutEntry? (fields : List (String × Ty)) : Option LayoutEntry :=
  let rec go (offset maxAlign : Nat) (offsets : List (String × Nat)) :
      List (String × Ty) → Option (Nat × Nat × List (String × Nat))
    | [] => some (offset, maxAlign, offsets)
    | (name, ty) :: rest =>
        match ty.byteSize?, ty.alignOf? with
        | some sz, some al =>
            if al = 0 then none
            else
              let off := ((offset + al - 1) / al) * al
              go (off + sz) (max maxAlign al) (offsets ++ [(name, off)]) rest
        | _, _ => none
  match go 0 1 [] fields with
  | some (size, maxAlign, offsets) =>
      let final := ((size + maxAlign - 1) / maxAlign) * maxAlign
      some ⟨final, offsets⟩
  | none => none

/-! ## Comptime checks -/

/-- The comptime assertions the fast path uses: `@sizeOf(T) == n`,
`@offsetOf(T, f) == n`, and a boolean condition (for `@compileError` guards).
They are checked by `Program.wf`, not evaluated at runtime. -/
inductive ComptimeAssertion where
  | sizeOfEq (ty : Ty) (n : Nat)
  | offsetOfEq (ty : Ty) (field : String) (n : Nat)
  | condition (b : Bool) (msg : String)

namespace ComptimeAssertion

/-- Check one comptime assertion against the layout table. A struct's size or
field offset is read from the table; a non-aggregate's size is the modeled
`Ty.byteSize?`. `@offsetOf` on a non-aggregate is rejected. -/
def holds (lt : LayoutTable) : ComptimeAssertion → Bool
  | .sizeOfEq ty n =>
      match ty with
      | .strct name _ _ =>
          match lt.lookup name with
          | some e => decide (e.size = n)
          | none => false
      | _ => decide (ty.byteSize? = some n)
  | .offsetOfEq ty field n =>
      match ty with
      | .strct name _ _ =>
          match lt.lookup name with
          | some e => decide (lookupPair? e.offsets field = some n)
          | none => false
      | _ => false
  | .condition b _ => b

end ComptimeAssertion

/-! ## Operators, patterns, casts -/

inductive BinOp where
  | add | sub | addWrap | subWrap | mul | mulWrap
  | eq | ne | lt | le | gt | ge
  | and | or
  | bitAnd | bitOr | bitXor | shl | shr
deriving Repr, BEq, DecidableEq

inductive UnOp where
  | not
  | neg
  | bitNot
deriving Repr, BEq, DecidableEq

/-- An explicit coercion or builtin cast. `ascribe` is `@as` and the ordinary
widening/slice coercions; `intCast`/`truncate` check a runtime range;
`bitCast` reinterprets equal-size representations; `ptrCast`/`alignCast`/
`constCast` are the pointer casts the fast path uses; `intFromPtr` converts
a pointer descriptor to its packed `usize` address. -/
inductive CastKind where
  | ascribe
  | intCast
  | truncate
  | bitCast
  | ptrCast
  | intFromPtr
  | alignCast
  | constCast
deriving Repr, BEq, DecidableEq

/-- The memory ordering tag of an atomic access. Z0 executes one task at a
time, so a load or store is a sequentially ordered checked access; the tag is
retained so the acquire/release contract of the source call is explicit. -/
inductive AtomicOrder where
  | relaxed | acquire | release | acqRel | seqCst
deriving Repr, BEq, DecidableEq

namespace AtomicOrder

/-- An atomic load may be relaxed, acquire or sequentially consistent. -/
def loadOK : AtomicOrder → Bool
  | .acquire | .seqCst | .relaxed => true
  | .release | .acqRel => false

/-- An atomic store may be relaxed, release or sequentially consistent. -/
def storeOK : AtomicOrder → Bool
  | .release | .seqCst | .relaxed => true
  | .acquire | .acqRel => false

end AtomicOrder

/-- Whether a type has a modeled scalar atomic access width. -/
def atomicElemOK (t : Ty) : Bool :=
  match t with
  | .bool => true
  | .int _ b => decide (0 < (b + 7) / 8) && t.wf
  | _ => false

/-- The error codes of the Zig `std.fmt.ParseIntError` declaration, in source
order: `Overflow` then `InvalidCharacter`. -/
def parseIntOverflowCode : Nat := 0
def parseIntInvalidCharacterCode : Nat := 1
def parseIntErrorCodes : List Nat :=
  [parseIntOverflowCode, parseIntInvalidCharacterCode]

/-- The result type `ParseIntError!i32` of the modeled base-10 `i32`
`std.fmt.parseInt` source form. -/
def parseIntErrorTy : Ty := .errorUnion parseIntErrorCodes Ty.i32

/-- The builtins the fast path uses: the comptime layout builtins (`@sizeOf`,
`@offsetOf`, `@max`, `@min`), the memory builtins `memset` and `memcpy`
(`@memset`, `@memcpy`), the atomic load/store builtins (`@atomicLoad`,
`@atomicStore`) with their ordering tags, `splat`, the trailing-zero count
`ctz` (`@ctz`), the leading-zero count `clz` (`@clz`), boolean-to-integer
`intFromBool` (`@intFromBool`), the lane-wise vector OR reduction
`@reduce(.Or, …)`, and the internal Z0 encoding builtins `sliceToEnd`,
`fieldSlice (field : String)`, `memOrder`, and `parseIntI32` emitted by the
source encoder for a slice range, for a range over a struct's fixed-array
field through a pointer, for `std.mem.order(u8, a, b)`, and for the base-10
`i32` `std.fmt.parseInt`; these are internal encoding forms, not Zig source
spellings. -/
inductive Builtin where
  | sizeOf | offsetOf | memset | memcpy | sliceToEnd | fieldSlice (field : String)
  | max | min | splat | ctz | clz | intFromBool | reduceOr | memOrder | parseIntI32
  | atomicLoad (order : AtomicOrder) | atomicStore (order : AtomicOrder)
deriving Repr, BEq, DecidableEq

/-- A `switch` pattern. `intExact`/`intRange` match integer values,
`enumVariant` a tagged enum variant, `errorName` an error value, and `else_`
the default arm. -/
inductive Pat where
  | intExact (n : Nat)
  | intRange (lo hi : Nat)
  | enumVariant (name : String)
  | errorName (name : Nat)
  | else_
deriving Repr, BEq, DecidableEq

namespace Pat

/-- Whether a pattern is well formed at a scrutinee type. -/
def wfAt (t : Ty) : Pat → Bool
  | .intExact _ => t.isInt
  | .intRange lo hi => t.isInt && decide (lo ≤ hi)
  | .enumVariant name => t.hasVariant name
  | .errorName _ => t.isErrorUnion
  | .else_ => true

end Pat

/-! ## Expressions -/

/-- A typed core expression. Every node carries the result type the
elaborator assigned it; `Expr.wf` checks the node's operands and that the
carried type is the one the rule produces. This keeps the operational
semantics total and independent of a type-inference engine. -/
inductive Expr where
  | unitLit (s : Span)
  | boolLit (s : Span) (b : Bool)
  | intLit (s : Span) (ty : Ty) (v : Nat)
  | f64Lit (s : Span) (bits : UInt64)
  /-- A string literal, evaluated as a read-only byte slice; `@offsetOf` also
  matches it directly as the field-name argument. -/
  | strLit (s : Span) (v : String)
  /-- An error literal at its full error-union type. -/
  | errLit (s : Span) (ty : Ty) (name : Nat)
  /-- `null` at its optional type. -/
  | nullLit (s : Span) (ty : Ty)
  | undefinedLit (s : Span) (ty : Ty)
  | local (s : Span) (x : LocalId) (ty : Ty)
  | binop (s : Span) (ty : Ty) (op : BinOp) (a b : Expr)
  | unop (s : Span) (ty : Ty) (op : UnOp) (a : Expr)
  | cast (s : Span) (k : CastKind) (ty : Ty) (e : Expr)
  | index (s : Span) (ty : Ty) (e i : Expr)
  | len (s : Span) (e : Expr)
  | subslice (s : Span) (ty : Ty) (e lo hi : Expr)
  | field (s : Span) (ty : Ty) (e : Expr) (name : String)
  /-- `e.?` at the payload type. -/
  | unwrapOpt (s : Span) (ty : Ty) (e : Expr)
  /-- `e orelse d`, at the payload type. -/
  | orelseE (s : Span) (ty : Ty) (e d : Expr)
  /-- `e catch |x| d`, at the payload type. `x` binds the error value. -/
  | catchE (s : Span) (ty : Ty) (errs : ErrorSet) (e : Expr) (x : LocalId) (d : Expr)
  /-- `try e`, at the payload type; `errs` is the propagated set. -/
  | tryE (s : Span) (ty : Ty) (errs : ErrorSet) (e : Expr)
  | switchE (s : Span) (ty : Ty) (scrut : Expr) (arms : List (Pat × Expr))
      (dflt : Option Expr)
  /-- A lazy `if cond then thenE else elseE` expression at its branch type. -/
  | ifE (s : Span) (ty : Ty) (cond thenE elseE : Expr)
  | call (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
  | callExtern (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
  | callIndirect (s : Span) (ty : Ty) (callee : Expr) (args : List Expr)
  | builtin (s : Span) (ty : Ty) (b : Builtin) (args : List Expr)
  /-- A type used as a comptime argument. No runtime value. -/
  | typeRef (s : Span) (ref : Ty)
  | structLit (s : Span) (ty : Ty) (fields : List (String × Expr))
  | arrayLit (s : Span) (ty : Ty) (elems : List Expr)
  | addrOf (s : Span) (ty : Ty) (e : Expr)
  | deref (s : Span) (ty : Ty) (e : Expr)
  | comptimeConst (s : Span) (ty : Ty) (name : String)
  /-- A module-level table global, read as a value; the table is data pinned
  by the source program metadata, not evaluated at runtime. -/
  | tableConst (s : Span) (ty : Ty) (name : String)
deriving BEq
inductive Stmt where
  | skip (s : Span)
  | seq (s : Span) (a b : Stmt)
  | decl (s : Span) (m : Mutability) (x : LocalId) (ty : Ty) (init : Expr)
      (body : Stmt)
  | assign (s : Span) (x : LocalId) (rhs : Expr)
  | store (s : Span) (base idx rhs : Expr)
  | storeField (s : Span) (base : Expr) (field : String) (rhs : Expr)
  | block (s : Span) (body : Stmt)
  | ite (s : Span) (cond : Expr) (then_ else_ : Stmt)
  /-- `if (scrut) |x| then else`, binding the optional payload. -/
  | ifOpt (s : Span) (scrut : Expr) (x : LocalId) (then_ else_ : Stmt)
  /-- `while (cond) : (cont) body`. -/
  | while (s : Span) (cond : Expr) (cont : Option Expr) (body : Stmt)
  /-- `for (iter) |x| body`, binding each slice element in turn. -/
  | sliceFor (s : Span) (iter : Expr) (x : LocalId) (body : Stmt)
  /-- A comptime-unrolled `inline for`, `n` iterations binding `x` to `0…n-1`. -/
  | inlineFor (s : Span) (n : Nat) (x : LocalId) (body : Stmt)
  | brk (s : Span)
  | cont (s : Span)
  | ret (s : Span) (e : Expr)
  /-- `try e |x| body`: binds the payload of a successful error union. -/
  | tryStmt (s : Span) (e : Expr) (x : LocalId) (body : Stmt)
  | switchStmt (s : Span) (scrut : Expr) (arms : List (Pat × Stmt))
      (dflt : Option Stmt)
  | deferStmt (s : Span) (body : Stmt)
  | errdeferStmt (s : Span) (body : Stmt)
  | exprStmt (s : Span) (e : Expr)
  | comptimeCheck (s : Span) (cond : Bool) (msg : String)
deriving BEq
namespace Expr

/-- The carried result type. -/
def ty : Expr → Ty
  | .unitLit _ => .unit
  | .boolLit _ _ => .bool
  | .intLit _ t _ => t
  | .f64Lit _ _ => .f64
  | .strLit _ _ => .slice true Ty.u8
  | .errLit _ t _ => t
  | .nullLit _ t => t
  | .undefinedLit _ t => t
  | .local _ _ t => t
  | .binop _ t _ _ _ => t
  | .unop _ t _ _ => t
  | .cast _ _ t _ => t
  | .index _ t _ _ => t
  | .len _ _ => Ty.usize
  | .subslice _ t _ _ _ => t
  | .field _ t _ _ => t
  | .unwrapOpt _ t _ => t
  | .orelseE _ t _ _ => t
  | .catchE _ t _ _ _ _ => t
  | .tryE _ t _ _ => t
  | .switchE _ t _ _ _ => t
  | .ifE _ t _ _ _ => t
  | .call _ _ t _ => t
  | .callExtern _ _ t _ => t
  | .callIndirect _ t _ _ => t
  | .builtin _ t _ _ => t
  | .typeRef _ _ => .unit
  | .structLit _ t _ => t
  | .arrayLit _ t _ => t
  | .addrOf _ t _ => t
  | .deref _ t _ => t
  | .comptimeConst _ t _ => t
  | .tableConst _ t _ => t

def span : Expr → Span
  | .unitLit s => s
  | .boolLit s _ => s
  | .intLit s _ _ => s
  | .f64Lit s _ => s
  | .strLit s _ => s
  | .errLit s _ _ => s
  | .nullLit s _ => s
  | .undefinedLit s _ => s
  | .local s _ _ => s
  | .binop s _ _ _ _ => s
  | .unop s _ _ _ => s
  | .cast s _ _ _ => s
  | .index s _ _ _ => s
  | .len s _ => s
  | .subslice s _ _ _ _ => s
  | .field s _ _ _ => s
  | .unwrapOpt s _ _ => s
  | .orelseE s _ _ _ => s
  | .catchE s _ _ _ _ _ => s
  | .tryE s _ _ _ => s
  | .switchE s _ _ _ _ => s
  | .ifE s _ _ _ _ => s
  | .call s _ _ _ => s
  | .callExtern s _ _ _ => s
  | .callIndirect s _ _ _ => s
  | .builtin s _ _ _ => s
  | .typeRef s _ => s
  | .structLit s _ _ => s
  | .arrayLit s _ _ => s
  | .addrOf s _ _ => s
  | .deref s _ _ => s
  | .comptimeConst s _ _ => s
  | .tableConst s _ _ => s

end Expr

namespace Stmt

def span : Stmt → Span
  | .skip s => s
  | .seq s _ _ => s
  | .decl s _ _ _ _ _ => s
  | .assign s _ _ => s
  | .store s _ _ _ => s
  | .storeField s _ _ _ => s
  | .block s _ => s
  | .ite s _ _ _ => s
  | .ifOpt s _ _ _ _ => s
  | .while s _ _ _ => s
  | .sliceFor s _ _ _ => s
  | .inlineFor s _ _ _ => s
  | .brk s => s
  | .cont s => s
  | .ret s _ => s
  | .tryStmt s _ _ _ => s
  | .switchStmt s _ _ _ => s
  | .deferStmt s _ => s
  | .errdeferStmt s _ => s
  | .exprStmt s _ => s
  | .comptimeCheck s _ _ => s

end Stmt

/-! ## Function signatures and programs -/

structure Param where
  span : Span
  id : LocalId
  ty : Ty
deriving Repr, BEq

/-- A function's calling convention. `zig` is the default internal convention;
`c` marks a C-ABI function that may be exported. -/
inductive CallConv where
  | zig | c
deriving Repr, BEq, DecidableEq

structure Func where
  span : Span
  id : Nat
  params : List Param
  ret : Ty
  body : Stmt
  callconv : CallConv := .zig
deriving BEq

structure ExternDecl where
  id : Nat
  params : List Ty
  ret : Ty
  variadic : Bool
  cCall : Bool
deriving Repr, BEq

/-- A callable signature: parameter types, result type, and whether extra
arguments are admitted. -/
structure Sig where
  params : List Ty
  ret : Ty
  variadic : Bool
deriving Repr, BEq

/-- A scalar global constant declared at module scope: its name, its declared
type, and its value as a natural number payload. -/
structure GlobalDecl where
  name : String
  ty : Ty
  value : Nat
deriving Repr, BEq

namespace GlobalDecl

/-- Conservative well-formedness of a scalar global: the type is admitted and
the payload fits its representable scalar range (`bool` is `0` or `1`, an
integer is below `2 ^ bits`, an `f64` is a 64-bit pattern below `2 ^ 64`). -/
def wf (d : GlobalDecl) : Bool :=
  d.ty.wf &&
    match d.ty with
    | .int _ b => decide (d.value < 2 ^ b)
    | .bool => decide (d.value ≤ 1)
    | .f64 => decide (d.value < 2 ^ 64)
    | _ => false

end GlobalDecl

/-- A module-level table global's literal data: scalars or nested arrays. -/
inductive TableVal where
  | scalar (n : Nat)
  | array (xs : List TableVal)
deriving Repr, BEq

namespace TableVal

/-- Conservative element-wise fit of literal table data against its declared
type. `f64` elements are 64-bit bit patterns; aggregates other than arrays and
pointer-shaped tables are outside the admitted table subset. -/
def fits : TableVal → Ty → Bool
  | .scalar n, .bool => decide (n ≤ 1)
  | .scalar n, .int _ b => decide (n < 2 ^ b)
  | .scalar n, .f64 => decide (n < 2 ^ 64)
  | .array xs, .array k elem =>
      decide (xs.length = k) && xs.all (fun x => x.fits elem)
  | _, _ => false

end TableVal

/-- One module-level table global: its name, declared type, and literal data. -/
structure TableDecl where
  name : String
  ty : Ty
  value : TableVal
deriving Repr, BEq

namespace TableDecl

def wf (d : TableDecl) : Bool := d.ty.wf && d.value.fits d.ty

end TableDecl

/-- An export's linker linkage. Only strong linkage is modeled. -/
inductive ExportLinkage where
  | strong
deriving Repr, BEq, DecidableEq

/-- An export's symbol visibility. -/
inductive ExportVisibility where
  | default | hidden
deriving Repr, BEq, DecidableEq

/-- One exported symbol: its external name, target function id, linkage, and
visibility. -/
structure ExportDecl where
  name : String
  target : Nat
  linkage : ExportLinkage
  visibility : ExportVisibility
deriving Repr, BEq, DecidableEq

/-- The source-level program interface: functions, extern declarations, the
entry function, the aggregate layout facts the comptime checks consume,
the scalar global constants, and exported symbol metadata. -/
structure Program where
  funcs : List Func
  externs : List ExternDecl
  asserts : List ComptimeAssertion
  entry : Nat
  layout : LayoutTable
  globals : List GlobalDecl := []
  tables : List TableDecl := []
  exports : List ExportDecl := []

namespace Program

def func? (p : Program) (id : Nat) : Option Func :=
  p.funcs.find? (fun f => f.id == id)

def extern? (p : Program) (id : Nat) : Option ExternDecl :=
  p.externs.find? (fun e => e.id == id)

def export? (p : Program) (name : String) : Option ExportDecl :=
  p.exports.find? (fun e => e.name == name)

def withoutExports (p : Program) : Program :=
  { p with exports := [] }

def sig? (p : Program) (id : Nat) : Option Sig :=
  match p.func? id with
  | some f => some ⟨f.params.map (fun x => x.ty), f.ret, false⟩
  | none =>
      match p.extern? id with
      | some e => some ⟨e.params, e.ret, e.variadic⟩
      | none => none

def entryOk (p : Program) : Bool := (p.func? p.entry).isSome

def namesUnique (p : Program) : Bool :=
  let names := p.funcs.map (fun f => f.id) ++ p.externs.map (fun e => e.id)
  names.all (fun n => decide ((names.filter (fun m => m == n)).length = 1))

def globalsUnique (p : Program) : Bool :=
  let names := p.globals.map (fun g => g.name)
  names.all (fun n => decide ((names.filter (fun m => m == n)).length = 1))

def tablesUnique (p : Program) : Bool :=
  let names := p.tables.map (fun t => t.name)
  names.all (fun n => decide ((names.filter (fun m => m == n)).length = 1))

def exportsUnique (p : Program) : Bool :=
  let names := p.exports.map (fun e => e.name)
  names.all (fun n => decide ((names.filter (fun m => m == n)).length = 1))

end Program

namespace ExportDecl

/-- Conservative well-formedness of an export declaration: a nonempty symbol
name, a target resolving to a function with the C calling convention, and
C-ABI-compatible parameter and return types. -/
def wf (p : Program) (e : ExportDecl) : Bool :=
  decide (e.name.length > 0) &&
    match p.func? e.target with
    | some f =>
        ((match f.callconv with
          | .c => true
          | .zig => false) &&
          (f.params.all (fun x => x.ty.cAbiOK) && f.ret.cAbiOK))
    | none => false

end ExportDecl

/-! ## Static contract -/

/-- The local typing context, innermost first: each binding carries its type and
mutability. -/
abbrev LocalCtx := List (LocalId × Ty × Mutability)

namespace LocalCtx

def lookup (Γ : LocalCtx) (x : LocalId) : Option (Ty × Mutability) :=
  lookupPair? Γ x

def idsUnique (Γ : LocalCtx) : Bool :=
  Γ.all (fun (x, _, _) => decide ((Γ.filter (fun (y, _, _) => y == x)).length = 1))

end LocalCtx

/-- Whether `cast k` is admitted from `from` to `to`. `ascribe` admits the
same type, integer widening, and the slice/pointer const/widening forms used by
the fast path. `intCast` checks representability at runtime; `truncate`
requires a narrowing integer cast; `bitCast` requires equal byte sizes and
integer/`f64` endpoints; the pointer casts require pointer endpoints. -/
def castOK (k : CastKind) (src to : Ty) : Bool :=
  match k with
  | .ascribe =>
      src == to ||
      (match src, to with
       | _, .optional target => src == target
       | _, _ => false) ||
      (src.isInt && to.isInt && src.bits ≤ to.bits) ||
      (match src, to with
       | .slice false e, .slice true e' => e == e'
       | .ptr false e, .ptr true e' => e == e'
       | .manyPtr false e, .manyPtr true e' => e == e'
       | .array _ e, .slice true e' => e == e'
       | .array _ e, .manyPtr false e' => e == e'
       | .ptr c e, .manyPtr c' e' => c == c' && e == e'
       | .slice c e, .manyPtr c' e' => c == c' && e == e'
       | _, _ => false)
  | .intCast => src.isInt && to.isInt
  | .truncate => src.isInt && to.isInt && to.bits ≤ src.bits
  | .bitCast =>
      (src.byteSize?.isSome && src.byteSize? == to.byteSize? &&
        ((src.isInt || src == .f64) && (to.isInt || to == .f64))) ||
      (match src, to with
       | .vector n .bool, .int false w => decide (n = w)
       | _, _ => false)
  | .ptrCast => src.isPointer && to.isPointer
  | .intFromPtr => src.isPointer && to == Ty.usize
  | .alignCast => src == to
  | .constCast => src.isPointer && to.isPointer

/-- A binary operator's carried result type, given its operands' types. -/
def binOpTy (op : BinOp) (a b : Ty) : Option Ty :=
  match op with
  | .eq | .ne =>
      if a == b then
        match a with
        | .vector n _ => some (.vector n .bool)
        | _ => some .bool
      else none
  | .lt | .le | .gt | .ge =>
      if a == b then
        match a with
        | .vector n e => if e.isInt then some (.vector n .bool) else none
        | _ => if a.isInt then some .bool else none
      else none
  | .and | .or => if a == .bool && b == .bool then some .bool else none
  | .add =>
      if a.ptrAddOK && b.isUnsigned then some a
      else if a == b && a.isInt then some a else none
  | .sub | .addWrap | .subWrap | .mul | .mulWrap =>
      if a == b && a.isInt then some a else none
  | .bitAnd | .bitOr | .bitXor =>
      if a == b then
        match a with
        | .vector _ e => if e == .bool || e.isUnsigned then some a else none
        | _ => if a.isUnsigned then some a else none
      else none
  | .shl | .shr =>
      if a.isUnsigned && b.isUnsigned then some a else none

def unOpTy (op : UnOp) (a : Ty) : Option Ty :=
  match op with
  | .not => if a == .bool then some .bool else none
  | .neg => if a.isInt then some a else none
  | .bitNot => if a.isUnsigned then some a else none

/-- Whether a statement's return expression is admitted at the function's
return type. An error-union function admits the success payload (implicit
`ok` wrapping), an error value of a subset set (implicit `err`), or the full
error-union type. -/
def retOK (ret : Ty) (e : Expr) : Bool :=
  e.ty == ret ||
    match ret, e.ty with
    | .errorUnion errs ok, t =>
        (t == ok) ||
        (match t with
         | .errorUnion errs' _ => errs'.subset errs
         | _ => false)
    | _, _ => false

/-- Whether a pointer-shaped field type can be packed into an eight-byte field
slot and decoded back. Sentinel and function pointers are refused; pointers to
core pointees and to empty struct types carry enough type information to decode
their raw address slot. -/
def ptrFieldOK (t : Ty) : Bool :=
  match t with
  | .ptr _ elem | .manyPtr _ elem =>
      (elem.toCoreTy?).isSome ||
        (match elem with
         | .strct _ _ [] => true
         | _ => false)
  | .optional e =>
      match e with
      | .ptr _ elem | .manyPtr _ elem =>
          (elem.toCoreTy?).isSome ||
            (match elem with
             | .strct _ _ [] => true
             | _ => false)
      | .errorUnion _ _ => true
      | _ => false
  | _ => false

/-- The slot size of one leaf field value: scalar leaf fields use their
modeled byte size and representable pointer-shaped fields occupy eight bytes. -/
def leafSlotSize? (t : Ty) : Option Nat :=
  match t with
  | .bool | .int _ 8 | .int _ 32 | .int _ 64 | .f64 => t.byteSize?
  | .ptr _ _ | .manyPtr _ _ | .optional _ =>
      if ptrFieldOK t then some 8 else none
  | _ => none

/-- Whether a field value is a scalar or a representable pointer-shaped
value, i.e. a leaf the heap field read and write model handles directly. -/
def fieldLeafOK (t : Ty) : Bool :=
  (leafSlotSize? t).isSome

/-- The slot size of a field value under a layout table: leaf fields use their
modeled byte or pointer size, and a one-level plain struct uses its layout
entry only when every leaf subfield has an in-bounds offset and slot within
the inner size. Nested structs and other aggregates have no slot. -/
def fieldSlotSize? (lt : LayoutTable) (t : Ty) : Option Nat :=
  match leafSlotSize? t with
  | some sz => some sz
  | none =>
      match t with
      | .strct name _ fs =>
          match lt.lookup name with
          | some e =>
              if fs.all (fun (fn, ft) =>
                  match leafSlotSize? ft, lookupPair? e.offsets fn with
                  | some sz, some off => decide (off + sz ≤ e.size)
                  | _, _ => false) then
                some e.size
              else none
          | none => none
      | _ => none

/-- The byte size of a field type written through a single-item pointer. -/
def fieldStorableSize? (lt : LayoutTable) (t : Ty) : Option Nat :=
  fieldSlotSize? lt t

/-- Whether a field value of type `t` can be read through a pointer field
read: leaf scalar and representable pointer fields are read directly, and a
one-level plain struct field is readable when every subfield is a leaf field. -/
def fieldReadable? (t : Ty) : Bool :=
  match t with
  | .bool | .int _ 8 | .int _ 32 | .int _ 64 | .f64 => true
  | .ptr _ _ | .manyPtr _ _ | .optional _ => fieldLeafOK t
  | .strct _ _ fs => fs.all (fun p => fieldLeafOK p.2)
  | _ => false

/-- Whether a field value of type `t` can be written through a pointer field
store: leaf fields are written directly or packed, and a one-level plain
struct field is written by its leaf fields at their pinned offsets. -/
def fieldStorable? (lt : LayoutTable) (t : Ty) : Bool :=
  match t with
  | .bool | .int _ 8 | .int _ 32 | .int _ 64 | .f64 => true
  | .ptr _ _ | .manyPtr _ _ | .optional _ => fieldLeafOK t
  | .strct name _ fs =>
      match lt.lookup name with
      | some e =>
          fs.all (fun (fn, ft) =>
            fieldLeafOK ft &&
            match lookupPair? e.offsets fn, fieldSlotSize? lt ft with
            | some off, some sz => decide (off + sz ≤ e.size)
            | _, _ => false)
      | none => false
  | _ => false

/-- The layout-checked element type of a fixed-array struct field reached
through a single-item pointer, paired with the pointer's constness. The field
must be an array whose layout slot lies wholly inside the struct entry. -/
def fieldSliceElem? (p : Program) (baseTy : Ty) (field : String) :
    Option (Bool × Ty) :=
  match baseTy with
  | .ptr c (.strct sn _ fts) =>
      match lookupPair? fts field, p.layout.lookup sn with
      | some (.array n elem), some entry =>
          match lookupPair? entry.offsets field, elem.byteSize? with
          | some off, some sz =>
              if decide (off + n * sz ≤ entry.size) then some (c, elem) else none
          | _, _ => none
      | _, _ => none
  | _ => none

/-- The descriptor element type for an addressable plain-struct field: modeled
scalar/pointer/optional fields map through `Ty.toCoreTy?`; a byte array
`[N]u8` uses the byte descriptor `Core.Ty.u8`. -/
def addrOfFieldCore? (fty : Ty) : Option Zjson.Core.Ty :=
  match fty with
  | .array _ (.int false 8) => some .u8
  | _ => fty.toCoreTy?

/-- Whether `t` is a mutable single-item pointer to a field `name` of a plain
struct through a mutable pointer receiver `base`, with the field's declared type
matching the carried `Expr.field` type and its modeled byte slot contained in the
supplied layout entry. The field is addressed in place; its value is not read. -/
def addrOfFieldOK (p : Program) (t : Ty) (e : Expr) : Bool :=
  match t, e with
  | .ptr false fty, .field _ ety base name =>
      (match base.ty with
       | .ptr false (.strct sn false fts) =>
           (lookupPair? fts name == some ety) &&
             (ety == fty) &&
             (addrOfFieldCore? ety).isSome &&
             (match ety.byteSize?, p.layout.lookup sn with
              | some sz, some entry =>
                  match lookupPair? entry.offsets name with
                  | some off => decide (off + sz ≤ entry.size)
                  | none => false
              | _, _ => false)
       | _ => false)
  | _, _ => false

/-- Conservative expression well-formedness at a function return type and a
local context. The carried type must be the rule's result type. -/
def Expr.wf (p : Program) (ret : Ty) (Γ : LocalCtx) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, .unitLit s => s.wf
  | fuel + 1, .boolLit s _ => s.wf
  | fuel + 1, .intLit s t v =>
      s.wf && t.wf &&
        (match t with
         | .int _ b => decide (v < 2 ^ b)
         | _ => false)
  | fuel + 1, .f64Lit s _ => s.wf
  | fuel + 1, .strLit s _ => s.wf
  | fuel + 1, .errLit s t name =>
      s.wf && t.wf &&
        (match t with
         | .errorUnion errs _ => errs.contains name
         | _ => false)
  | fuel + 1, .nullLit s t => s.wf && t.wf && t.isOptional
  | fuel + 1, .undefinedLit s t => s.wf && t.wf
  | fuel + 1, .local s x t => s.wf && ((Γ.lookup x).map (fun p => p.1) == some t)
  | fuel + 1, .binop s t op a b =>
      s.wf && a.wf p ret Γ fuel && b.wf p ret Γ fuel &&
        (binOpTy op a.ty b.ty == some t)
  | fuel + 1, .unop s t op a =>
      s.wf && a.wf p ret Γ fuel && (unOpTy op a.ty == some t)
  | fuel + 1, .cast s k t e =>
      s.wf && e.wf p ret Γ fuel && castOK k e.ty t
  | fuel + 1, .index s t e i =>
      s.wf && e.wf p ret Γ fuel && i.wf p ret Γ fuel && i.ty.isInt &&
        (e.ty.indexElem? == some t)
  | fuel + 1, .len s e =>
      s.wf && e.wf p ret Γ fuel && e.ty.lenElem?.isSome
  | fuel + 1, .subslice s t e lo hi =>
      s.wf && e.wf p ret Γ fuel && lo.wf p ret Γ fuel && hi.wf p ret Γ fuel &&
        lo.ty.isInt && hi.ty.isInt &&
        (match e.ty, t with
         | .slice c elem, .slice c' elem' => c == c' && elem == elem'
         | .manyPtr c elem, .slice c' elem' => c == c' && elem == elem'
         | _, _ => false)
  | fuel + 1, .field s t e name =>
      s.wf && e.wf p ret Γ fuel &&
        ((e.ty.fieldType? name == some t) ||
          match e.ty with
          | .ptr _ elem =>
              match elem with
              | .strct nm _ _ =>
                  match elem.fieldType? name with
                  | some fty =>
                      fty == t && fieldReadable? t &&
                        (match p.layout.lookup nm, fieldSlotSize? p.layout t with
                         | some entry, some sz =>
                             match lookupPair? entry.offsets name with
                             | some off => decide (off + sz ≤ entry.size)
                             | none => false
                         | _, _ => false)
                  | none => false
              | _ => false
          | _ => false)
  | fuel + 1, .unwrapOpt s t e =>
      s.wf && e.wf p ret Γ fuel && (e.ty == .optional t)
  | fuel + 1, .orelseE s t e d =>
      s.wf && e.wf p ret Γ fuel && d.wf p ret Γ fuel &&
        (e.ty == .optional t) && t == d.ty
  | fuel + 1, .catchE s t errs e x d =>
      s.wf && e.wf p ret Γ fuel &&
        d.wf p ret ((x, .errorUnion errs t, .const) :: Γ) fuel &&
        (e.ty == .errorUnion errs t)
  | fuel + 1, .tryE s t errs e =>
      s.wf && e.wf p ret Γ fuel && (e.ty == .errorUnion errs t) &&
        (match ret with
         | .errorUnion retErrs _ => errs.subset retErrs
         | _ => false)
  | fuel + 1, .switchE s t scrut arms dflt =>
      s.wf && scrut.wf p ret Γ fuel &&
        arms.all (fun (pat, body) =>
          pat.wfAt scrut.ty && body.wf p ret Γ fuel && body.ty == t) &&
        (match dflt with
         | some d => d.wf p ret Γ fuel && d.ty == t
         | none => true)
  | fuel + 1, .ifE s t cond thenE elseE =>
      s.wf && t.wf && cond.wf p ret Γ fuel && cond.ty == .bool &&
        thenE.wf p ret Γ fuel && elseE.wf p ret Γ fuel &&
        thenE.ty == t && elseE.ty == t
  | fuel + 1, .call s fid t args =>
      s.wf &&
        (match p.sig? fid with
         | some sig =>
             decide (args.length = sig.params.length) &&
               (args.zip sig.params).all (fun (e, pty) => e.wf p ret Γ fuel && e.ty == pty) &&
               t == sig.ret && (sig.variadic || decide (args.length = sig.params.length))
         | none => false)
  | fuel + 1, .callExtern s fid t args =>
      s.wf &&
        (match p.sig? fid with
         | some sig =>
             decide (args.length = sig.params.length) &&
               (args.zip sig.params).all (fun (e, pty) => e.wf p ret Γ fuel && e.ty == pty) &&
               t == sig.ret && (sig.variadic || decide (args.length = sig.params.length))
         | none => false)
  | fuel + 1, .callIndirect s t callee args =>
      s.wf && callee.wf p ret Γ fuel &&
        (match callee.ty with
         | .fnPtr params fret _ =>
             decide (args.length = params.length) &&
               (args.zip params).all (fun (e, pty) => e.wf p ret Γ fuel && e.ty == pty) &&
               t == fret
         | _ => false)
  | fuel + 1, .builtin s t b args =>
      s.wf && args.all (fun a => a.wf p ret Γ fuel) &&
        (match b, args, t with
         | .sizeOf, [_], .usize => true
         | .offsetOf, [_, _], .usize => true
         | .memcpy, [d, s], .unit =>
             (match d.ty, s.ty with
              | .slice false de, .slice true se => de == se && de.copyElemOK
              | _, _ => false)
         | .memset, [d, v], .unit =>
             (match d.ty, v.ty with
              | .slice false elem, vt => vt == elem && elem.copyElemOK
              | _, _ => false)
         | .sliceToEnd, [base, lo], tt =>
             lo.ty.isInt &&
               (match base.ty, tt with
                | .slice c elem, .slice c' elem' => c == c' && elem == elem'
                | _, _ => false)
         | .fieldSlice fname, [base, lo], tt =>
             lo.ty.isInt &&
               (match fieldSliceElem? p base.ty fname, tt with
                | some (c, elem), .slice c' elem' => c == c' && elem == elem'
                | _, _ => false)
         | .fieldSlice fname, [base, lo, hi], tt =>
             lo.ty.isInt && hi.ty.isInt &&
               (match fieldSliceElem? p base.ty fname, tt with
                | some (c, elem), .slice c' elem' => c == c' && elem == elem'
                | _, _ => false)
         | .max, [a, b'], tt => a.ty == b'.ty && tt == a.ty
         | .min, [a, b'], tt => a.ty == b'.ty && tt == a.ty
         | .splat, [a], tt =>
             tt.wf &&
               (match tt with
                | .vector _ e => a.ty == e
                | .array _ e => a.ty == e
                | _ => false)
         | .ctz, [a], tt =>
             tt.isUnsigned && tt.wf && a.ty == tt
         | .clz, [a], tt =>
             tt.isUnsigned && tt.wf &&
               (match a.ty.clzResult? with
                | some rt => rt == tt
                | none => false)
         | .intFromBool, [a], tt =>
             a.ty == .bool && tt.isUnsigned && tt.wf
         | .reduceOr, [a], tt =>
             tt.isUnsigned && tt.wf &&
               (match a.ty with
                | .vector _ e => e == tt
                | _ => false)
         | .memOrder, [a, b'], tt =>
             tt == Ty.u8 &&
               (match a.ty, b'.ty with
                | .slice _ e1, .slice _ e2 => e1 == Ty.u8 && e2 == Ty.u8
                | _, _ => false)
         | .parseIntI32, [a], tt =>
             tt == parseIntErrorTy &&
               (match a.ty with
                | .slice _ e1 => e1 == Ty.u8
                | _ => false)
         | .atomicLoad order, [ptr], tt =>
             order.loadOK && atomicElemOK tt &&
               (match ptr.ty with
                | .ptr _ elem => elem == tt
                | _ => false)
         | .atomicStore order, [ptr, v], tt =>
             order.storeOK && tt == Ty.unit && atomicElemOK v.ty &&
               (match ptr.ty with
                | .ptr false elem => elem == v.ty
                | _ => false)
         | _, _, _ => false)
  | fuel + 1, .typeRef s _ => s.wf
  | fuel + 1, .structLit s t fields =>
      s.wf && t.wf &&
        (match t with
         | .strct _ _ fs =>
             decide (fields.length = fs.length) && fs.all (fun (name, fty) =>
               match lookupPair? fields name with
               | some e => e.wf p ret Γ fuel && e.ty == fty
               | none => false)
         | _ => false)
  | fuel + 1, .arrayLit s t elems =>
      s.wf && t.wf &&
        (match t with
         | .array n elem => decide (elems.length = n) && elems.all (fun e => e.wf p ret Γ fuel && e.ty == elem)
         | _ => false)
  | fuel + 1, .addrOf s t e =>
      s.wf &&
        (match e with
         | .field _ _ base _ =>
             t.wf && addrOfFieldOK p t e && base.wf p ret Γ fuel
         | _ =>
             e.wf p ret Γ fuel &&
               (match t with
                | .ptr _ elem => elem == e.ty
                | .manyPtr _ elem => elem == e.ty
                | _ => false))
  | fuel + 1, .deref s t e =>
      s.wf && e.wf p ret Γ fuel && (e.ty.ptrElem? == some t)
  | fuel + 1, .comptimeConst s t name =>
      s.wf && t.wf &&
        (match p.globals.find? (fun d => d.name == name) with
         | some g => (g.ty == t) && g.wf
         | none => false)
  | fuel + 1, .tableConst s t name =>
      s.wf && t.wf &&
        (match p.tables.find? (fun d => d.name == name) with
         | some d => (d.ty == t) && d.wf
         | none => false)

/-- Conservative statement well-formedness at a return type, signature
environment, layout table, and local context. -/
def Stmt.wf (p : Program) (ret : Ty) (Γ : LocalCtx) : Nat → Stmt → Bool
  | 0, _ => false
  | fuel + 1, .skip s => s.wf
  | fuel + 1, .seq s a b => s.wf && a.wf p ret Γ fuel && b.wf p ret Γ fuel
  | fuel + 1, .decl s m x ty init body =>
      s.wf && ty.wf && init.wf p ret Γ fuel && init.ty == ty &&
        LocalCtx.lookup Γ x == none &&
        body.wf p ret ((x, ty, m) :: Γ) fuel
  | fuel + 1, .assign s x rhs =>
      s.wf &&
        (match LocalCtx.lookup Γ x with
         | some (ty, m) => m == .var && rhs.wf p ret Γ fuel && rhs.ty == ty
         | none => false)
  | fuel + 1, .store s base idx rhs =>
      s.wf && base.wf p ret Γ fuel && idx.wf p ret Γ fuel && rhs.wf p ret Γ fuel && idx.ty.isInt &&
        (match base.ty with
         | .slice false elem => rhs.ty == elem
         | .manyPtr false elem => rhs.ty == elem
         | .ptr false elem => rhs.ty == elem
         | _ => false)
  | fuel + 1, .storeField s base field rhs =>
      s.wf && base.wf p ret Γ fuel && rhs.wf p ret Γ fuel &&
        (match base.ty with
         | .strct _ _ _ =>
             match base.ty.fieldType? field with
             | some ty => rhs.ty == ty
             | none => false
         | .ptr false elem =>
             match elem.fieldType? field with
             | some ty =>
                 rhs.ty == ty &&
                   fieldStorable? p.layout ty &&
                   (match elem with
                    | .strct name _ _ =>
                        match p.layout.lookup name with
                        | some entry =>
                            match lookupPair? entry.offsets field,
                                fieldStorableSize? p.layout ty with
                            | some off, some sz => decide (off + sz ≤ entry.size)
                            | _, _ => false
                        | none => false
                    | _ => false)
             | none => false
         | _ => false)
  | fuel + 1, .block s body => s.wf && body.wf p ret Γ fuel
  | fuel + 1, .ite s cond t e =>
      s.wf && cond.wf p ret Γ fuel && cond.ty == .bool && t.wf p ret Γ fuel && e.wf p ret Γ fuel
  | fuel + 1, .ifOpt s scrut x t e =>
      s.wf && scrut.wf p ret Γ fuel &&
        (match scrut.ty with
         | .optional elem => t.wf p ret ((x, elem, .const) :: Γ) fuel && e.wf p ret Γ fuel
         | _ => false)
  | fuel + 1, .while s cond contE body =>
      s.wf && cond.wf p ret Γ fuel && cond.ty == .bool &&
        (match contE with
         | some c => c.wf p ret Γ fuel
         | none => true) &&
        body.wf p ret Γ fuel
  | fuel + 1, .sliceFor s iter x body =>
      s.wf && iter.wf p ret Γ fuel &&
        (match iter.ty with
         | .slice _ elem =>
             elem.wf && LocalCtx.lookup Γ x == none &&
               body.wf p ret ((x, elem, .const) :: Γ) fuel
         | _ => false)
  | fuel + 1, .inlineFor s n x body =>
      s.wf && body.wf p ret ((x, Ty.usize, .const) :: Γ) fuel
  | fuel + 1, .brk s => s.wf
  | fuel + 1, .cont s => s.wf
  | fuel + 1, .ret s e => s.wf && e.wf p ret Γ fuel && retOK ret e
  | fuel + 1, .tryStmt s e x body =>
      s.wf && e.wf p ret Γ fuel &&
        (match e.ty, ret with
         | .errorUnion errs payload, .errorUnion retErrs _ =>
             errs.subset retErrs &&
               LocalCtx.lookup Γ x == none &&
               body.wf p ret ((x, payload, .const) :: Γ) fuel
         | _, _ => false)
  | fuel + 1, .switchStmt s scrut arms dflt =>
      s.wf && scrut.wf p ret Γ fuel &&
        arms.all (fun (pat, body) => pat.wfAt scrut.ty && body.wf p ret Γ fuel) &&
        (match dflt with
         | some d => d.wf p ret Γ fuel
         | none => true)
  | fuel + 1, .deferStmt s body => s.wf && body.wf p ret Γ fuel
  | fuel + 1, .errdeferStmt s body => s.wf && body.wf p ret Γ fuel
  | fuel + 1, .exprStmt s e => s.wf && e.wf p ret Γ fuel
  | fuel + 1, .comptimeCheck s cond _ => s.wf && cond

namespace Func

/-- A function body is checked under its parameter context. -/
def wf (p : Program) (f : Func) : Bool :=
  f.span.wf && f.ret.wf &&
    f.params.all (fun x => x.span.wf && x.ty.wf) &&
    (f.params.map (fun x => x.id)).all
      (fun x => decide ((f.params.filter (fun y => y.id == x)).length = 1)) &&
    Stmt.wf p f.ret (f.params.map (fun x => (x.id, x.ty, .const))) (4096) f.body

end Func

namespace Program

/-- The decidable program contract: unique names, a resolving entry, every
function body well typed, every extern signature well formed, every comptime
assertion true under the layout table, and every export declaration targeting
a C-ABI-compatible function with a unique symbol name. -/
def wf (p : Program) : Bool :=
  (p.entryOk && p.namesUnique &&
    p.funcs.all (Func.wf p) &&
    p.externs.all (fun e => e.params.all Ty.wf && e.ret.wf) &&
    p.asserts.all (ComptimeAssertion.holds p.layout) &&
    p.globals.all GlobalDecl.wf && p.globalsUnique &&
    p.exports.all (ExportDecl.wf p) && p.exportsUnique) &&
    (p.tables.all TableDecl.wf && p.tablesUnique)

end Program

end Zjson.Theory.ZigSubset
