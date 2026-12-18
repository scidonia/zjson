/-
Runtime values, their carried types, and the local environment of the subset.

A value carries the type information the semantics needs to interpret it:
scalars know their signedness and width, slices and pointers know their element
type, optionals know their payload type, vectors know their lane element type
and lanes, and error unions, enums, and structs carry their full `Ty`.
Aggregate values live in locals; aggregate *memory* layout is a `LayoutTable`
fact, not a modeled byte layout.
-/

import Zjson.Core.Basic
import Zjson.Theory.ZigSubset.Syntax

namespace Zjson.Theory.ZigSubset

open Zjson.Core (SliceDesc PtrDesc AccessMode)

/-! ## Scalar values -/

/-- A scalar runtime value. An integer payload is an in-range unsigned bit
pattern; a signed value's interpretation is outside the modeled arithmetic
(subset arithmetic is unsigned, and signed integers cross only the extern ABI). -/
inductive SVal where
  | unit
  | bool (b : Bool)
  | int (signed : Bool) (bits : Nat) (v : Nat)
  | f64 (bits : UInt64)
deriving Repr, BEq, DecidableEq

namespace SVal

/-- Build a scalar of a type from a natural number. `bool` maps nonzero to
`true`; an integer requires the bit pattern to fit its width; an `f64` is a
64-bit pattern below `2 ^ 64`; every other type is rejected. -/
def ofIntAt? (t : Ty) (n : Nat) : Option SVal :=
  match t with
  | .bool => if n ≤ 1 then some (.bool (decide (n ≠ 0))) else none
  | .int s b => if n < 2 ^ b then some (.int s b n) else none
  | .f64 => if n < 2 ^ 64 then some (.f64 (UInt64.ofNat n)) else none
  | _ => none

end SVal

/-! ## Runtime values -/

/-- A runtime value. `slice`/`manyPtr`/`singlePtr` pair the byte-oriented model
descriptor with the logical element type, because the descriptor's own
`Core.Ty` cannot express the fast path's struct and opaque element types.
`err`/`ok` carry the full error-union type, so `Val.ty?` is total. -/
instance : BEq AccessMode where
  beq a b :=
    match a, b with
    | .readOnly, .readOnly => true
    | .writable, .writable => true
    | _, _ => false

instance : BEq SliceDesc where
  beq a b :=
    a.alloc == b.alloc && a.offset == b.offset && a.length == b.length && a.mode == b.mode

instance : BEq PtrDesc where
  beq a b :=
    a.alloc == b.alloc && a.offset == b.offset && a.elem == b.elem &&
      a.isConst == b.isConst && a.many == b.many

inductive Val where
  | scalar (v : SVal)
  | slice (d : SliceDesc) (elem : Ty)
  | manyPtr (d : PtrDesc) (elem : Ty)
  | singlePtr (d : PtrDesc) (elem : Ty)
  | opt (elem : Ty) (v : Option Val)
  | array (elem : Ty) (elems : List Val)
  | vector (elem : Ty) (elems : List Val)
  | err (ty : Ty) (name : Nat)
  | ok (ty : Ty) (v : Val)
  | enum (ty : Ty) (variant : String) (n : Nat)
  | strct (ty : Ty) (fields : List (String × Val))
  | fnPtr (ty : Ty) (fid : Nat)
deriving Repr

namespace Val

/-- The carried type of a value. Function pointers carry their signature type;
every other constructor carries enough to return its `Ty`. -/
def ty? : Val → Option Ty
  | .scalar .unit => some .unit
  | .scalar (.bool _) => some .bool
  | .scalar (.int s b _) => some (.int s b)
  | .scalar (.f64 _) => some .f64
  | .slice d e => some (.slice (decide (d.mode = .readOnly)) e)
  | .manyPtr d e => some (.manyPtr d.isConst e)
  | .singlePtr d e => some (.ptr d.isConst e)
  | .opt e _ => some (.optional e)
  | .array e elems => some (.array elems.length e)
  | .vector e elems => some (.vector elems.length e)
  | .err t _ => some t
  | .ok t _ => some t
  | .enum t _ _ => some t
  | .strct t _ => some t
  | .fnPtr t _ => some t

/-- Decode a packed 32.32 (allocation identity, byte offset) address into a
pointer value at the requested pointer type. Core pointees use their constant
element type; an empty-struct pointee uses a byte placeholder descriptor for
the raw address slot. -/
def decodePackedPtr? (isConst many : Bool) (elem : Ty) (n : Nat) : Option Val :=
  if n < 2 ^ 64 then
    let core? : Option Zjson.Core.Ty :=
      match elem.toCoreTy? with
      | some core => some core
      | none =>
          match elem with
          | .strct _ _ [] => some .u8
          | _ => none
    match core? with
    | some core =>
        let d : PtrDesc :=
          { alloc := n / 2 ^ 32, offset := n % 2 ^ 32, elem := core,
            isConst := isConst, many := many }
        some (if many then .manyPtr d elem else .singlePtr d elem)
    | none => none
  else none

/-- Build a value at a type. Scalars use the scalar constructor; pointer and
optional-pointer types decode the packed address the field store wrote. -/
def ofIntAt? : Ty → Nat → Option Val
  | .ptr c elem, n => decodePackedPtr? c false elem n
  | .manyPtr c elem, n => decodePackedPtr? c true elem n
  | .optional e, n =>
      if ptrFieldOK (.optional e) then
        if n < 2 ^ 64 then
          match e with
          | .ptr c elem =>
              if n = 0 then some (.opt e none)
              else (decodePackedPtr? c false elem (n - 1)).map (fun v => .opt e (some v))
          | .manyPtr c elem =>
              if n = 0 then some (.opt e none)
              else (decodePackedPtr? c true elem (n - 1)).map (fun v => .opt e (some v))
          | .errorUnion errs _ =>
              if n = 0 then some (.opt e none)
              else if errs.contains (n - 1) then
                some (.opt e (some (.err e (n - 1))))
              else none
          | _ => none
        else none
      else (SVal.ofIntAt? (.optional e) n).map Val.scalar
  | t, n => (SVal.ofIntAt? t n).map Val.scalar

/-- The natural reading of an integer scalar. -/
def asNat? : Val → Option Nat
  | .scalar (.int _ _ n) => some n
  | .scalar (.bool b) => some (if b then 1 else 0)
  | _ => none

/-- The boolean reading of a boolean scalar. -/
def asBool? : Val → Option Bool
  | .scalar (.bool b) => some b
  | _ => none

/-- The payload of a `some` optional, if the value is one. -/
def asOpt? : Val → Option (Option Val)
  | .opt _ v => some v
  | _ => none

/-- The error name of an error value. -/
def asErr? : Val → Option Nat
  | .err _ n => some n
  | _ => none

/-- The payload of a successful error union, if the value is one. -/
def asOk? : Val → Option Val
  | .ok _ v => some v
  | _ => none

/-- The elements of an array value. -/
def asArray? : Val → Option (List Val)
  | .array _ elems => some elems
  | _ => none

/-- A field read from a struct value. -/
def field? (v : Val) (name : String) : Option Val :=
  match v with
  | .strct _ fields => lookupPair? fields name
  | _ => none

/-- The carried type of a value equals `t`. -/
def hasTy (v : Val) (t : Ty) : Bool := v.ty? == some t

end Val

mutual
/-- Materialize literal table data at a declared type. -/
def TableVal.toValList? (elem : Ty) : List TableVal → Option (List Val)
  | [] => some []
  | x :: xs =>
      match TableVal.toVal? elem x, TableVal.toValList? elem xs with
      | some v, some vs => some (v :: vs)
      | _, _ => none

def TableVal.toVal? (ty : Ty) : TableVal → Option Val
  | .scalar n => (SVal.ofIntAt? ty n).map Val.scalar
  | .array xs =>
      match ty with
      | .array k elem =>
          if xs.length = k then
            (TableVal.toValList? elem xs).map (fun vs => Val.array elem vs)
          else none
      | _ => none
end

private def svalEqD : SVal → SVal → Bool
  | .unit, .unit => true
  | .bool b1, .bool b2 => decide (b1 = b2)
  | .int s1 w1 n1, .int s2 w2 n2 => decide (s1 = s2 ∧ w1 = w2 ∧ n1 = n2)
  | .f64 u1, .f64 u2 => decide (u1 = u2)
  | _, _ => false

private theorem svalEqD_sound (a b : SVal) (h : svalEqD a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [svalEqD, decide_eq_true_eq]

private theorem svalEqD_refl (a : SVal) : svalEqD a a = true := by
  cases a <;> simp [svalEqD]

mutual
/-- Transparent structural equality on values. -/
def valEqD : Val → Val → Bool
  | .scalar a, .scalar b => svalEqD a b
  | .slice d1 t1, .slice d2 t2 => decide (d1 = d2) && Ty.eq t1 t2
  | .manyPtr d1 t1, .manyPtr d2 t2 => decide (d1 = d2) && Ty.eq t1 t2
  | .singlePtr d1 t1, .singlePtr d2 t2 => decide (d1 = d2) && Ty.eq t1 t2
  | .opt t1 o1, .opt t2 o2 =>
      Ty.eq t1 t2 &&
        (match o1, o2 with
         | none, none => true
         | some a, some b => valEqD a b
         | _, _ => false)
  | .array t1 xs1, .array t2 xs2 => Ty.eq t1 t2 && valListEqD xs1 xs2
  | .vector t1 xs1, .vector t2 xs2 => Ty.eq t1 t2 && valListEqD xs1 xs2
  | .err t1 k1, .err t2 k2 => Ty.eq t1 t2 && decide (k1 = k2)
  | .ok t1 v1, .ok t2 v2 => Ty.eq t1 t2 && valEqD v1 v2
  | .enum t1 s1 k1, .enum t2 s2 k2 => Ty.eq t1 t2 && decide (s1 = s2 ∧ k1 = k2)
  | .strct t1 fs1, .strct t2 fs2 => Ty.eq t1 t2 && fieldValEqD fs1 fs2
  | .fnPtr t1 f1, .fnPtr t2 f2 => Ty.eq t1 t2 && decide (f1 = f2)
  | _, _ => false
/-- Transparent equality on value lists. -/
def valListEqD : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => valEqD a b && valListEqD as bs
  | _, _ => false
/-- Transparent equality on struct-value field lists. -/
def fieldValEqD : List (String × Val) → List (String × Val) → Bool
  | [], [] => true
  | (nm1, v1) :: r1, (nm2, v2) :: r2 =>
      decide (nm1 = nm2) && valEqD v1 v2 && fieldValEqD r1 r2
  | _, _ => false
end

/-- Transparent equality on optional values. -/
def optValEqD : Option Val → Option Val → Bool
  | none, none => true
  | some a, some b => valEqD a b
  | _, _ => false

private theorem valEqD_opt (t1 : Ty) (o1 : Option Val)
    (t2 : Ty) (o2 : Option Val) :
    valEqD (.opt t1 o1) (.opt t2 o2) = (Ty.eq t1 t2 && optValEqD o1 o2) := by
  cases o1 <;> cases o2 <;> rfl

mutual
private theorem valEqD_sound : (a b : Val) → valEqD a b = true → a = b
  | .scalar v1, b, h => by
      cases b with
      | scalar v2 =>
          simp only [valEqD] at h
          exact congrArg Val.scalar (svalEqD_sound v1 v2 h)
      | _ => simp [valEqD] at h
  | .slice d1 t1, b, h => by
      cases b with
      | slice d2 t2 =>
          simp only [valEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨hd, ht⟩
          rw [hd, Ty.eq_sound ht]
      | _ => simp [valEqD] at h
  | .manyPtr d1 t1, b, h => by
      cases b with
      | manyPtr d2 t2 =>
          simp only [valEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨hd, ht⟩
          rw [hd, Ty.eq_sound ht]
      | _ => simp [valEqD] at h
  | .singlePtr d1 t1, b, h => by
      cases b with
      | singlePtr d2 t2 =>
          simp only [valEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨hd, ht⟩
          rw [hd, Ty.eq_sound ht]
      | _ => simp [valEqD] at h
  | .opt t1 o1, b, h => by
      cases b with
      | opt t2 o2 =>
          rw [valEqD_opt] at h
          simp only [Bool.and_eq_true] at h
          rcases h with ⟨ht, ho⟩
          rw [Ty.eq_sound ht]
          cases o1 with
          | none =>
              cases o2 with
              | none => rfl
              | some _ => simp [optValEqD] at ho
          | some a =>
              cases o2 with
              | none => simp [optValEqD] at ho
              | some b2 =>
                  simp only [optValEqD] at ho
                  rw [valEqD_sound a b2 ho]
      | _ => simp [valEqD] at h
  | .array t1 xs1, b, h => by
      cases b with
      | array t2 xs2 =>
          simp only [valEqD, Bool.and_eq_true] at h
          rcases h with ⟨ht, hxs⟩
          rw [Ty.eq_sound ht, valListEqD_sound xs1 xs2 hxs]
      | _ => simp [valEqD] at h
  | .vector t1 xs1, b, h => by
      cases b with
      | vector t2 xs2 =>
          simp only [valEqD, Bool.and_eq_true] at h
          rcases h with ⟨ht, hxs⟩
          rw [Ty.eq_sound ht, valListEqD_sound xs1 xs2 hxs]
      | _ => simp [valEqD] at h
  | .err t1 k1, b, h => by
      cases b with
      | err t2 k2 =>
          simp only [valEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨ht, hk⟩
          rw [Ty.eq_sound ht, hk]
      | _ => simp [valEqD] at h
  | .ok t1 v1, b, h => by
      cases b with
      | ok t2 v2 =>
          simp only [valEqD, Bool.and_eq_true] at h
          rcases h with ⟨ht, hv⟩
          rw [Ty.eq_sound ht, valEqD_sound v1 v2 hv]
      | _ => simp [valEqD] at h
  | .enum t1 s1 k1, b, h => by
      cases b with
      | enum t2 s2 k2 =>
          simp only [valEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨ht, ⟨hs, hk⟩⟩
          rw [Ty.eq_sound ht, hs, hk]
      | _ => simp [valEqD] at h
  | .strct t1 fs1, b, h => by
      cases b with
      | strct t2 fs2 =>
          simp only [valEqD, Bool.and_eq_true] at h
          rcases h with ⟨ht, hfs⟩
          rw [Ty.eq_sound ht, fieldValEqD_sound fs1 fs2 hfs]
      | _ => simp [valEqD] at h
  | .fnPtr t1 f1, b, h => by
      cases b with
      | fnPtr t2 f2 =>
          simp only [valEqD, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨ht, hf⟩
          rw [Ty.eq_sound ht, hf]
      | _ => simp [valEqD] at h

private theorem valListEqD_sound : (xs ys : List Val) →
    valListEqD xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> simp [valListEqD] at h <;> rfl
  | x :: xs, ys, h => by
      cases ys with
      | nil => simp [valListEqD] at h
      | cons y ys' =>
          simp only [valListEqD, Bool.and_eq_true] at h
          rcases h with ⟨hxy, hrest⟩
          rw [valEqD_sound x y hxy, valListEqD_sound xs ys' hrest]

private theorem fieldValEqD_sound : (xs ys : List (String × Val)) →
    fieldValEqD xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> simp [fieldValEqD] at h <;> rfl
  | (nm1, v1) :: r1, ys, h => by
      cases ys with
      | nil => simp [fieldValEqD] at h
      | cons q ys' =>
          cases q with
          | mk nm2 v2 =>
              simp only [fieldValEqD, Bool.and_eq_true, decide_eq_true_eq] at h
              rcases h with ⟨⟨hnm, hv⟩, hrest⟩
              rw [hnm, valEqD_sound v1 v2 hv, fieldValEqD_sound r1 ys' hrest]
end

private theorem optValEqD_sound : (a b : Option Val) →
    optValEqD a b = true → a = b
  | none, b, h => by cases b <;> simp [optValEqD] at h <;> rfl
  | some x, b, h => by
      cases b with
      | none => simp [optValEqD] at h
      | some y =>
          simp only [optValEqD] at h
          rw [valEqD_sound x y h]

mutual
private theorem valEqD_refl : (a : Val) → valEqD a a = true
  | .scalar v => by simp [valEqD, svalEqD_refl]
  | .slice d t => by simp [valEqD, Ty.eq_refl]
  | .manyPtr d t => by simp [valEqD, Ty.eq_refl]
  | .singlePtr d t => by simp [valEqD, Ty.eq_refl]
  | .opt t o => by
      cases o with
      | none => simp [valEqD, Ty.eq_refl]
      | some v => simp [valEqD, Ty.eq_refl, valEqD_refl v]
  | .array t xs => by simp [valEqD, Ty.eq_refl, valListEqD_refl xs]
  | .vector t xs => by simp [valEqD, Ty.eq_refl, valListEqD_refl xs]
  | .err t k => by simp [valEqD, Ty.eq_refl]
  | .ok t v => by simp [valEqD, Ty.eq_refl, valEqD_refl v]
  | .enum t s k => by simp [valEqD, Ty.eq_refl]
  | .strct t fs => by simp [valEqD, Ty.eq_refl, fieldValEqD_refl fs]
  | .fnPtr t f => by simp [valEqD, Ty.eq_refl]

private theorem valListEqD_refl : (xs : List Val) → valListEqD xs xs = true
  | [] => by simp [valListEqD]
  | v :: vs => by simp [valListEqD, valEqD_refl v, valListEqD_refl vs]

private theorem fieldValEqD_refl : (fs : List (String × Val)) →
    fieldValEqD fs fs = true
  | [] => by simp [fieldValEqD]
  | (nm, v) :: rest => by simp [fieldValEqD, valEqD_refl v, fieldValEqD_refl rest]
end

private theorem optValEqD_refl (o : Option Val) : optValEqD o o = true := by
  cases o with
  | none => simp [optValEqD]
  | some v => simp [optValEqD, valEqD_refl v]

/-- Transparent structural equality on values. -/
def Val.eq (a b : Val) : Bool := valEqD a b

/-- Equality of values is sound. -/
theorem Val.eq_sound {a b : Val} (h : Val.eq a b = true) : a = b :=
  valEqD_sound a b h

/-- Equality of values is reflexive. -/
theorem Val.eq_refl (a : Val) : Val.eq a a = true :=
  valEqD_refl a

/-- Value equality holds exactly on equal values. -/
theorem Val.eq_iff (a b : Val) : Val.eq a b = true ↔ a = b :=
  ⟨Val.eq_sound, fun h => by subst h; exact Val.eq_refl a⟩

instance : BEq Val := ⟨Val.eq⟩

/-- A vector value carries its lane count and element type. -/
theorem Val.vector_ty (e : Ty) (xs : List Val) :
    (Val.vector e xs).ty? = some (.vector xs.length e) := rfl

/-- Vector value equality holds exactly on equal lane lists at the same element
type. -/
theorem Val.vector_eq_iff (e : Ty) (xs ys : List Val) :
    (Val.vector e xs == Val.vector e ys) = true ↔ xs = ys := by
  change valEqD (.vector e xs) (.vector e ys) = true ↔ xs = ys
  simp only [valEqD, Bool.and_eq_true]
  constructor
  · intro h
    exact valListEqD_sound xs ys h.2
  · rintro rfl
    exact ⟨Ty.eq_refl e, valListEqD_refl xs⟩

/-- Integer construction has the requested type. This is the type-discipline
fact arithmetic and the explicit integer casts use. -/
theorem Val.ofIntAt?_ty {t : Ty} {n : Nat} {s : Bool} {b : Nat}
    (ht : t = .int s b) (hn : n < 2 ^ b) :
    (Val.ofIntAt? t n).bind Val.ty? = some (some t) := by
  subst ht
  simp [Val.ofIntAt?, SVal.ofIntAt?, Val.ty?, hn]

/-! ## Local environments -/

/-- A local binding: identifier, value, and mutability. -/
structure Binding where
  id  : LocalId
  val : Val
  «mut» : Mutability
deriving Repr, BEq

/-- The local environment, innermost binding first. -/
abbrev Env := List Binding

namespace Env

inductive Error where
  | unbound (x : LocalId)
  | constAssign (x : LocalId)
deriving Repr, DecidableEq

def lookup : Env → LocalId → Option Binding
  | [], _ => none
  | b :: bs, x => if b.id = x then some b else lookup bs x

/-- Replace the value of a mutable binding. -/
def assign? : Env → LocalId → Val → Except Error Env
  | [], x, _ => .error (.unbound x)
  | b :: bs, x, v =>
      if b.id = x then
        if b.«mut» = .var then .ok ({ b with val := v } :: bs)
        else .error (.constAssign x)
      else
        match assign? bs x v with
        | .ok bs' => .ok (b :: bs')
        | .error e => .error e

/-- Drop the first binding of an identifier, ending its scope. -/
def drop : Env → LocalId → Env
  | [], _ => []
  | b :: bs, x => if b.id = x then bs else b :: drop bs x

/-- Bind a fresh local at the front. -/
def push (b : Binding) (l : Env) : Env := b :: l

/-- The parameter environment of a call, binding the arguments positionally as
immutable locals. -/
def ofParams (ps : List Param) (args : List Val) : Env :=
  (ps.zip args).map (fun (p, v) => ⟨p.id, v, .const⟩)

end Env

end Zjson.Theory.ZigSubset
