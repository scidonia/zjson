/-
# The single pass

The fused parser's value recursion and its document verdict.  The recursion is
`mutual` and structural on a shared path fuel; `0` is `.exhausted`, which the
entry maps to the model's single "cannot happen" status and which the budget law
shows is unreachable.  The container tails consume their own commas, so a
trailing comma reaches the value dispatch and is an `unexpectedByte`, exactly as
in `parseArray`/`parseObject`.
-/
import Zjson.ParserProof.ModelFused.Numbers
import Zjson.ParserProof.ModelFused.Strings

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ## Literals -/

/-- The first mismatching or missing literal byte's absolute offset. -/
def literalCheck (bs : Bytes) (start : Nat) : Nat → List UInt8 → Option Nat
  | _, [] => none
  | e, b :: t =>
      match bs[(start + e)]? with
      | some c => if c = b then literalCheck bs start (e + 1) t else some (start + e)
      | none => some (start + e)

/-- A literal word at `start`, with the run-end boundary the parser requires. -/
def literalWord (bs : Bytes) (start : Nat) (text : List UInt8) (v : Value)
    (hne : text ≠ []) : Step (Parsed start) :=
  match literalCheck bs start 0 text with
  | some off => .bad ⟨.badLiteral, off⟩
  | none =>
      match bs[start + text.length]? with
      | some c =>
          if isRunEnd c then
            .done ⟨v, start + text.length, by
              have hpos : 0 < text.length := by
                cases text with
                | nil => exact absurd rfl hne
                | cons _ _ => simp
              omega⟩
          else .bad ⟨.badLiteral, start + text.length⟩
      | none =>
          .done ⟨v, start + text.length, by
            have hpos : 0 < text.length := by
              cases text with
              | nil => exact absurd rfl hne
              | cons _ _ => simp
            omega⟩

/-- The literal at `start`. -/
def literalAt (bs : Bytes) (start : Nat) : Step (Parsed start) :=
  match bs[start]? with
  | some 0x74 => literalWord bs start [0x74, 0x72, 0x75, 0x65] (.bool true) (by simp)
  | some 0x66 =>
      literalWord bs start [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool false) (by simp)
  | some 0x6E => literalWord bs start [0x6E, 0x75, 0x6C, 0x6C] .null (by simp)
  | _ => .bad ⟨.unexpectedByte, start⟩

/-! ## The value recursion -/

mutual

/-- One value at `i` with nesting `depth`. -/
def parseValue (bs : Bytes) (i depth fuel : Nat) : Step (Parsed i) :=
  match fuel with
  | 0 => .exhausted
  | f + 1 =>
      match bs[i]? with
      | none => .bad ⟨.unexpectedByte, i⟩
      | some 0x7B =>
          if depth ≥ maxDepth then .depth i
          else
            match bs[skipFrom bs (i + 1)]? with
            | some 0x7D =>
                .done ⟨.object [], skipFrom bs (i + 1) + 1, by
                  unfold skipFrom
                  omega⟩
            | _ =>
                match parseMembersTail bs (skipFrom bs (i + 1)) (depth + 1) f with
                | .done t =>
                    .done ⟨.object t.members, t.next, by
                      have ht := t.moved
                      unfold skipFrom at ht
                      omega⟩
                | .bad r => .bad r
                | .depth o => .depth o
                | .exhausted => .exhausted
      | some 0x5B =>
          if depth ≥ maxDepth then .depth i
          else
            match bs[skipFrom bs (i + 1)]? with
            | some 0x5D =>
                .done ⟨.array [], skipFrom bs (i + 1) + 1, by
                  unfold skipFrom
                  omega⟩
            | _ =>
                match parseElemsTail bs (skipFrom bs (i + 1)) (depth + 1) f with
                | .done t =>
                    .done ⟨.array t.values, t.next, by
                      have ht := t.moved
                      unfold skipFrom at ht
                      omega⟩
                | .bad r => .bad r
                | .depth o => .depth o
                | .exhausted => .exhausted
      | some 0x22 => stringAt bs i
      | some 0x2D => numberAt bs i
      | some b =>
          if isDigit b then numberAt bs i
          else if (b = 0x74 ∨ b = 0x66 ∨ b = 0x6E) then literalAt bs i
          else .bad ⟨.unexpectedByte, i⟩

/-- The element tail at a value position; it consumes the comma after a value
and returns to a value position. -/
def parseElemsTail (bs : Bytes) (i childDepth fuel : Nat) : Step (ElemsTail i) :=
  match fuel with
  | 0 => .exhausted
  | f + 1 =>
      match parseValue bs i childDepth f with
      | .done p =>
          match bs[skipFrom bs p.next]? with
          | some 0x5D =>
              .done ⟨[p.value], skipFrom bs p.next + 1, by
                have hp := p.consumed
                unfold skipFrom
                omega⟩
          | some 0x2C =>
              match parseElemsTail bs (skipFrom bs (skipFrom bs p.next + 1))
                  childDepth f with
              | .done t =>
                  .done ⟨p.value :: t.values, t.next, by
                    have hp := p.consumed
                    have ht := t.moved
                    unfold skipFrom at ht
                    omega⟩
              | .bad r => .bad r
              | .depth o => .depth o
              | .exhausted => .exhausted
          | _ => .bad ⟨.expectedComma, skipFrom bs p.next⟩
      | .bad r => .bad r
      | .depth o => .depth o
      | .exhausted => .exhausted

/-- The member tail at a key position; it consumes the comma after a member and
checks the next key's quote. -/
def parseMembersTail (bs : Bytes) (i childDepth fuel : Nat) : Step (MembersTail i) :=
  match fuel with
  | 0 => .exhausted
  | f + 1 =>
      match bs[i]? with
      | some 0x22 =>
          match stringAt bs i with
          | .done kp =>
              match kp.value with
              | .string cs =>
                  match bs[skipFrom bs kp.next]? with
                  | some 0x3A =>
                      match parseValue bs (skipFrom bs (skipFrom bs kp.next + 1))
                          childDepth f with
                      | .done v =>
                          match bs[skipFrom bs v.next]? with
                          | some 0x7D =>
                              .done ⟨[(cs, v.value)], skipFrom bs v.next + 1, by
                                have hk := kp.consumed
                                have hv := v.consumed
                                unfold skipFrom at hv
                                unfold skipFrom
                                omega⟩
                          | some 0x2C =>
                              match parseMembersTail bs
                                  (skipFrom bs (skipFrom bs v.next + 1))
                                  childDepth f with
                              | .done t =>
                                  .done ⟨(cs, v.value) :: t.members, t.next, by
                                    have hk := kp.consumed
                                    have hv := v.consumed
                                    have ht := t.moved
                                    unfold skipFrom at hv ht
                                    omega⟩
                              | .bad r => .bad r
                              | .depth o => .depth o
                              | .exhausted => .exhausted
                          | _ => .bad ⟨.expectedComma, skipFrom bs v.next⟩
                      | .bad r => .bad r
                      | .depth o => .depth o
                      | .exhausted => .exhausted
                  | _ => .bad ⟨.expectedColon, skipFrom bs kp.next⟩
              | _ => .bad ⟨.unexpectedByte, i⟩
          | .bad r => .bad r
          | .depth o => .depth o
          | .exhausted => .exhausted
      | _ => .bad ⟨.unexpectedByte, i⟩

end

/-! ## The document verdict -/

/-- A refusal on a non-UTF-8 document is reported as `badUtf8` at the document's
end; otherwise it is the parser's own refusal. -/
def resolveRefusal (bs : Bytes) (r : Refusal) : Outcome :=
  if strictUtf8 bs then .invalid r else .invalid ⟨.badUtf8, bs.length⟩

/-- A depth verdict on a non-UTF-8 document is overridden the same way. -/
def resolveDepth (bs : Bytes) (o : Nat) : Outcome :=
  if strictUtf8 bs then .depthExceeded o else .invalid ⟨.badUtf8, bs.length⟩

/-- The single pass at an explicit fuel, including the trailing-data check. -/
def fusedParseWith (bs : Bytes) (fuel : Nat) : Outcome :=
  let i := skipFrom bs 0
  match parseValue bs i 0 fuel with
  | .done p =>
      let j := skipFrom bs p.next
      if j < bs.length then resolveRefusal bs ⟨.trailingData, j⟩ else .ok p.value
  | .bad r => resolveRefusal bs r
  | .depth o => resolveDepth bs o
  | .exhausted => .badTape

/-- The fused parser's document verdict. -/
def fusedParse (bs : Bytes) : Outcome :=
  fusedParseWith bs (docFuel bs)

end Zjson.ParserProof.ModelFused
