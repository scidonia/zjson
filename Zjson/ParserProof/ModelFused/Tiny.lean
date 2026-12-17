/-
# The tiny builder

The bounded direct builder for short documents.  It is accept-only: any escape,
control byte, raw noncharacter, inexact number, trailing junk or construction
case it cannot handle returns `none`, and the caller runs the single pass.  Its
accepted values are therefore always the single pass's values.

The mutual recursive descent carries an explicit fuel, as the single pass does;
fuel exhaustion is `none`, which is exactly the fallback.
-/
import Zjson.ParserProof.ModelFused.Bytes

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ## Leaves -/

/-- The tiny string at `q` (the opening quote).  No escapes, no controls, strict
raw UTF-8, no raw noncharacters. -/
def tinyStringGo (bs : Bytes) (i : Nat) (acc : List Nat) :
    List UInt8 → Option (List Nat × Nat)
  | [] => none
  | b :: rest =>
      if b = 0x22 then some (acc.reverse, i + 1)
      else if b == 0x5C || decide (b < 0x20) then none
      else if b < 0x80 then tinyStringGo bs (i + 1) (b.toNat :: acc) rest
      else
        match utf8Step bs i bs.length with
        | none => none
        | some (cp, k) =>
            if IsNoncharacter cp then none
            else
              match k, rest with
              | 2, _ :: rest1 => tinyStringGo bs (i + 2) (cp :: acc) rest1
              | 3, _ :: _ :: rest1 => tinyStringGo bs (i + 3) (cp :: acc) rest1
              | 4, _ :: _ :: _ :: rest1 => tinyStringGo bs (i + 4) (cp :: acc) rest1
              | _, _ => none

def tinyString (bs : Bytes) (q : Nat) : Option (Value × Nat) :=
  (tinyStringGo bs (q + 1) [] (bs.drop (q + 1)).toList).map
    (fun (cs, i) => (.string cs, i))

/-- The literal's bytes match at `start`. -/
def literalPrefixOk (bs : Bytes) (start : Nat) : Nat → List UInt8 → Bool
  | _, [] => true
  | e, b :: t =>
      match bs[(start + e)]? with
      | some c => (c == b) && literalPrefixOk bs start (e + 1) t
      | none => false

def tinyLit (bs : Bytes) (start : Nat) (text : List UInt8) (v : Value) :
    Option (Value × Nat) :=
  let after := start + text.length
  if literalPrefixOk bs start 0 text then
    match bs[after]? with
    | some c => if isRunEnd c then some (v, after) else none
    | none => some (v, after)
  else none

/-- A literal, with the token-run boundary the builder requires. -/
def tinyLiteral (bs : Bytes) (start : Nat) : Option (Value × Nat) :=
  match bs[start]? with
  | some 0x74 => tinyLit bs start [0x74, 0x72, 0x75, 0x65] (.bool true)
  | some 0x66 => tinyLit bs start [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool false)
  | some 0x6E => tinyLit bs start [0x6E, 0x75, 0x6C, 0x6C] .null
  | _ => none

/-- The tiny number scan's accumulator: the mantissa, its digit count, the
64-bit overflow flag, and the fraction digit count. -/
structure NumState where
  mant : Nat
  nd : Nat
  overflow : Bool
  frac : Nat

def stepMant (st : NumState) (dg : Nat) : NumState :=
  if st.nd < 19 then
    { st with mant := st.mant * 10 + dg, nd := st.nd + 1 }
  else if st.overflow then
    { st with nd := st.nd + 1 }
  else if st.mant > (18446744073709551615 - dg) / 10 then
    { st with overflow := true, nd := st.nd + 1 }
  else
    { st with mant := st.mant * 10 + dg, nd := st.nd + 1 }

def stepFrac (st : NumState) (dg : Nat) : NumState :=
  { stepMant st dg with frac := st.frac + 1 }

def scanMantGo (i : Nat) (st : NumState) : List UInt8 → NumState × Nat
  | [] => (st, i)
  | b :: rest =>
      if isDigit b then
        scanMantGo (i + 1) (stepMant st (b.toNat - 0x30)) rest
      else (st, i)

def scanMant (bs : Bytes) (i : Nat) (st : NumState) : NumState × Nat :=
  scanMantGo i st (bs.drop i).toList

def scanFracGo (i : Nat) (st : NumState) : List UInt8 → NumState × Nat
  | [] => (st, i)
  | b :: rest =>
      if isDigit b then
        scanFracGo (i + 1) (stepFrac st (b.toNat - 0x30)) rest
      else (st, i)

def scanFrac (bs : Bytes) (i : Nat) (st : NumState) : NumState × Nat :=
  scanFracGo i st (bs.drop i).toList

def scanExpGo (i : Nat) (e : Nat) (big : Bool) :
    List UInt8 → Nat × Bool × Nat
  | [] => (e, big, i)
  | b :: rest =>
      if isDigit b then
        let dg := b.toNat - 0x30
        if big then scanExpGo (i + 1) e true rest
        else if e < 100000 then scanExpGo (i + 1) (e * 10 + dg) false rest
        else scanExpGo (i + 1) e true rest
      else (e, big, i)

/-- The integer part: the leading zero, or the digit run. -/
def tinyIntScan (bs : Bytes) (j0 : Nat) (c0 : UInt8) :
    Option (NumState × Nat) :=
  if c0 = 0x30 then
    some ({ mant := 0, nd := 1, overflow := false, frac := 0 }, j0 + 1)
  else if (0x31 ≤ c0 ∧ c0 ≤ 0x39) then
    some (scanMant bs j0 { mant := 0, nd := 0, overflow := false, frac := 0 })
  else none

def tinyFracScan (bs : Bytes) (st : NumState) (j : Nat) :
    Option (NumState × Nat) :=
  match bs[j]? with
  | some 0x2E =>
      let k := j + 1
      match bs[k]? with
      | some b => if isDigit b then some (scanFrac bs k st) else none
      | none => none
  | _ => some (st, j)

/-- The exponent tail: its end, its signed value, the bigness flag, and whether
an exponent was present. -/
def tinyExpScan (bs : Bytes) (j : Nat) :
    Option (Nat × Int × Bool × Bool) :=
  match bs[j]? with
  | some e =>
      if (e = 0x65 ∨ e = 0x45) then
        let k0 := j + 1
        let esign : Int :=
          match bs[k0]? with
          | some 0x2D => -1
          | _ => 1
        let k :=
          match bs[k0]? with
          | some 0x2B => k0 + 1
          | some 0x2D => k0 + 1
          | _ => k0
        match bs[k]? with
        | some b =>
            if isDigit b then
              let (e, big, k2) := scanExpGo k 0 false (bs.drop k).toList
              let expI : Int := if big then 0 else esign * (e : Int)
              some (k2, expI, big, true)
            else none
        | none => none
      else some (j, 0, false, false)
  | none => some (j, 0, false, false)

/-- The tiny number: the exact scalar path with the source's exactness test. -/
def tinyNumber (bs : Bytes) (start : Nat) : Option (Value × Nat) :=
  let neg := bs[start]? = some 0x2D
  let j0 := if neg then start + 1 else start
  match bs[j0]? with
  | none => none
  | some c0 =>
      match tinyIntScan bs j0 c0 with
      | none => none
      | some (st1, j1) =>
          match tinyFracScan bs st1 j1 with
          | none => none
          | some (st2, j2) =>
              match tinyExpScan bs j2 with
              | none => none
              | some (j3, expI, big, hasExp) =>
                  let lex := (bs.drop start).take (j3 - start)
                  let finish : Option (Value × Nat) :=
                    if (st2.frac > 0 ∨ hasExp = true) then
                      let e10 : Int := expI - (st2.frac : Int)
                      if (st2.overflow = false ∧ big = false ∧ st2.nd ≤ 15 ∧
                          -22 ≤ e10 ∧ e10 ≤ 22) then
                        some (.number lex, j3)
                      else none
                    else if st2.overflow then none
                    else if neg then
                      if st2.mant ≤ 2 ^ 63 then some (.number lex, j3) else none
                    else some (.number lex, j3)
                  match bs[j3]? with
                  | some b => if isRunEnd b then finish else none
                  | none => finish

/-! ## The recursive descent -/

/- The tiny builder.  Every call is structural on the shared fuel. -/
mutual

/-- One value at `i`. -/
def tinyValue (bs : Bytes) (i fuel : Nat) : Option (Value × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match bs[i]? with
      | none => none
      | some 0x7B => tinyObject bs (i + 1) f
      | some 0x5B => tinyArray bs (i + 1) f
      | some 0x22 => tinyString bs i
      | some 0x2D => tinyNumber bs i
      | some b =>
          if isDigit b then tinyNumber bs i
          else if (b = 0x74 ∨ b = 0x66 ∨ b = 0x6E) then tinyLiteral bs i
          else none

/-- An array whose cursor is just past `[`. -/
def tinyArray (bs : Bytes) (i fuel : Nat) : Option (Value × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      let j := skipFrom bs i
      match bs[j]? with
      | some 0x5D => some (.array [], j + 1)
      | _ => tinyElems bs j f []

/-- An object whose cursor is just past `{`. -/
def tinyObject (bs : Bytes) (i fuel : Nat) : Option (Value × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      let j := skipFrom bs i
      match bs[j]? with
      | some 0x7D => some (.object [], j + 1)
      | _ => tinyMembers bs j f []

/-- The array elements, accumulating in reverse. -/
def tinyElems (bs : Bytes) (i fuel : Nat) (acc : List Value) : Option (Value × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match tinyValue bs i f with
      | none => none
      | some (v, next) =>
          let j := skipFrom bs next
          match bs[j]? with
          | some 0x5D => some (.array (v :: acc).reverse, j + 1)
          | some 0x2C => tinyElems bs (skipFrom bs (j + 1)) f (v :: acc)
          | _ => none

/-- The object members, accumulating in reverse. -/
def tinyMembers (bs : Bytes) (i fuel : Nat) (acc : List (List Nat × Value)) :
    Option (Value × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match bs[i]? with
      | some 0x22 =>
          match tinyString bs i with
          | some (.string cs, nk) =>
              let j := skipFrom bs nk
              match bs[j]? with
              | some 0x3A =>
                  let k := skipFrom bs (j + 1)
                  match tinyValue bs k f with
                  | some (v, nv) =>
                      let m := skipFrom bs nv
                      match bs[m]? with
                      | some 0x7D => some (.object ((cs, v) :: acc).reverse, m + 1)
                      | some 0x2C =>
                          tinyMembers bs (skipFrom bs (m + 1)) f ((cs, v) :: acc)
                      | _ => none
                  | none => none
              | _ => none
          | _ => none
      | _ => none

end

/-- The tiny builder's acceptance: a bounded nonempty document that the builder
consumes entirely. -/
def tinyAccept (bs : Bytes) : Option Value :=
  if (0 < bs.length ∧ bs.length ≤ tinyBound) then
    let i := skipFrom bs 0
    match tinyValue bs i (docFuel bs) with
    | some (v, j) => if skipFrom bs j = bs.length then some v else none
    | none => none
  else none

end Zjson.ParserProof.ModelFused
