/-
Source-derived C layout for the shipped `extern struct` declarations and the
sink's comptime layout assertions.

The declarations `PyObject` (`zigolean_dom.zig:29-32`), `S1Carry`, `S1Masks`,
`LoadsLimits` and `LoadsError` (`zigolean_sink.zig:30-56`), and the assertion
block (`zigolean_sink.zig:936-945`) are pinned verbatim in `Encoded.lean`.
The pure `externLayoutEntry?` computes each declaration's field offsets and
total size from its field types; the source encoder adds that derived entry to
the program's `LayoutTable` for every `extern struct` declaration and collects
the `@sizeOf`/`@offsetOf` `@compileError` guards as `Program.asserts`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

private abbrev s100 : Span := ⟨0, 100⟩

private def layoutSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

private def layoutCtx : EncCtx :=
  { spans := layoutSpans }

/-! ## Shipped declaration types -/

/-- The `PyObject` extern record: reference count and type pointer. -/
def layoutPyObjectTy : Ty :=
  .strct "PyObject" true
    [("ob_refcnt", Ty.isize), ("ob_type", .optional (.ptr false .opaque))]

/-- The `S1Carry` extern record: three carry words. -/
def layoutS1CarryTy : Ty :=
  .strct "S1Carry" true
    [("esc_open", Ty.u64), ("esc_ppar", Ty.u64), ("im_carry", Ty.u64)]

/-- The `S1Masks` extern record: six mask words. -/
def layoutS1MasksTy : Ty :=
  .strct "S1Masks" true
    [("quote", Ty.u64), ("delim", Ty.u64), ("in_string", Ty.u64),
     ("ws", Ty.u64), ("backslash", Ty.u64), ("ctl", Ty.u64)]

/-- The `LoadsLimits` extern record: three limits. -/
def layoutLoadsLimitsTy : Ty :=
  .strct "LoadsLimits" true
    [("max_input_bytes", Ty.u64), ("max_depth", Ty.u64),
     ("max_tokens", Ty.u64)]

/-- The `LoadsError` extern record: two `c_int` status words and an offset. -/
def layoutLoadsErrorTy : Ty :=
  .strct "LoadsError" true
    [("result", Ty.cInt), ("reason", Ty.cInt), ("offset", Ty.u64)]

/-! ## Derived C layouts -/

def layoutPyObjectEntry : LayoutEntry :=
  ⟨16, [("ob_refcnt", 0), ("ob_type", 8)]⟩

def layoutS1CarryEntry : LayoutEntry :=
  ⟨24, [("esc_open", 0), ("esc_ppar", 8), ("im_carry", 16)]⟩

def layoutS1MasksEntry : LayoutEntry :=
  ⟨48, [("quote", 0), ("delim", 8), ("in_string", 16), ("ws", 24),
      ("backslash", 32), ("ctl", 40)]⟩

def layoutLoadsLimitsEntry : LayoutEntry :=
  ⟨24, [("max_input_bytes", 0), ("max_depth", 8), ("max_tokens", 16)]⟩

def layoutLoadsErrorEntry : LayoutEntry :=
  ⟨16, [("result", 0), ("reason", 4), ("offset", 8)]⟩

def sinkDerivedLayout : LayoutTable :=
  [("S1Carry", layoutS1CarryEntry), ("S1Masks", layoutS1MasksEntry),
   ("LoadsLimits", layoutLoadsLimitsEntry), ("LoadsError", layoutLoadsErrorEntry)]

theorem pyObject_layout_derived :
    externLayoutEntry?
        [("ob_refcnt", Ty.isize), ("ob_type", .optional (.ptr false .opaque))] =
      some layoutPyObjectEntry := by decide

theorem s1Carry_layout_derived :
    externLayoutEntry?
        [("esc_open", Ty.u64), ("esc_ppar", Ty.u64), ("im_carry", Ty.u64)] =
      some layoutS1CarryEntry := by decide

theorem s1Masks_layout_derived :
    externLayoutEntry?
        [("quote", Ty.u64), ("delim", Ty.u64), ("in_string", Ty.u64),
         ("ws", Ty.u64), ("backslash", Ty.u64), ("ctl", Ty.u64)] =
      some layoutS1MasksEntry := by decide

theorem loadsLimits_layout_derived :
    externLayoutEntry?
        [("max_input_bytes", Ty.u64), ("max_depth", Ty.u64),
         ("max_tokens", Ty.u64)] =
      some layoutLoadsLimitsEntry := by decide

theorem loadsError_layout_derived :
    externLayoutEntry?
        [("result", Ty.cInt), ("reason", Ty.cInt), ("offset", Ty.u64)] =
      some layoutLoadsErrorEntry := by decide

/-! ## Comptime layout assertions -/

/-- The assertion list extracted from the sink comptime block in source order:
four aggregate sizes, the `LoadsError.offset` assertion, and the two record
width assertions from the final disjunctive guard. -/
def sinkComptimeAssertions : List ComptimeAssertion :=
  [.sizeOfEq layoutS1CarryTy 24,
   .sizeOfEq layoutS1MasksTy 48,
   .sizeOfEq layoutLoadsLimitsTy 24,
   .sizeOfEq layoutLoadsErrorTy 16,
   .offsetOfEq layoutLoadsErrorTy "offset" 8,
   .sizeOfEq Ty.u32 4,
   .sizeOfEq Ty.u64 8]

theorem sinkComptimeAssertions_hold :
    sinkComptimeAssertions.all (ComptimeAssertion.holds sinkDerivedLayout) = true := by
  decide

/-- The `@sizeOf(S1Carry) != 24` guard holds under the layout derived from the
shipped declaration. -/
theorem sink_sizeOf_S1Carry_holds :
    ComptimeAssertion.holds sinkDerivedLayout (.sizeOfEq layoutS1CarryTy 24) = true := by
  decide

/-- The `@offsetOf(LoadsError, "offset") != 8` guard holds under the layout
derived from the shipped declaration. -/
theorem sink_offsetOf_LoadsError_holds :
    ComptimeAssertion.holds sinkDerivedLayout
      (.offsetOfEq layoutLoadsErrorTy "offset" 8) = true := by
  decide

/-! ## Encoder source guards -/

private def comptimeAssertionEq (a b : ComptimeAssertion) : Bool :=
  match a, b with
  | .sizeOfEq t1 n1, .sizeOfEq t2 n2 => tyEqD t1 t2 && n1 == n2
  | .offsetOfEq t1 f1 n1, .offsetOfEq t2 f2 n2 =>
      tyEqD t1 t2 && f1 == f2 && n1 == n2
  | .condition b1 m1, .condition b2 m2 => b1 == b2 && m1 == m2
  | _, _ => false

#guard (match encodeSourceExtCtx? layoutCtx pyObjectDomSourceText with
  | some c =>
      c.types.find? (fun p => p.1 == "PyObject") ==
          some ("PyObject", layoutPyObjectTy) &&
        c.layout == [("PyObject", layoutPyObjectEntry)]
  | none => false)

#guard (match encodeSourceExtCtx? layoutCtx sinkAbiStructsSourceText with
  | some c =>
      c.types.find? (fun p => p.1 == "S1Carry") == some ("S1Carry", layoutS1CarryTy) &&
        c.types.find? (fun p => p.1 == "S1Masks") == some ("S1Masks", layoutS1MasksTy) &&
        c.types.find? (fun p => p.1 == "LoadsLimits") ==
          some ("LoadsLimits", layoutLoadsLimitsTy) &&
        c.types.find? (fun p => p.1 == "LoadsError") ==
          some ("LoadsError", layoutLoadsErrorTy) &&
        c.layout == sinkDerivedLayout
  | none => false)

#guard (match encodeSourceExtCtx? layoutCtx sinkAbiStructsSourceText with
  | none => false
  | some abiCtx =>
      match Zjson.JsonSurface.Syntax.parseExt sinkComptimeBlockSourceText with
      | .error _ => false
      | .ok m =>
          match encodeEncItems abiCtx m.items.toList [] with
          | .error _ => false
          | .ok (c', _) =>
              c'.asserts.length == sinkComptimeAssertions.length &&
                (c'.asserts.zip sinkComptimeAssertions).all
                  (fun p => comptimeAssertionEq p.1 p.2) &&
                c'.asserts.all (ComptimeAssertion.holds c'.layout) = true)

#print axioms pyObject_layout_derived
#print axioms s1Carry_layout_derived
#print axioms s1Masks_layout_derived
#print axioms loadsLimits_layout_derived
#print axioms loadsError_layout_derived
#print axioms sinkComptimeAssertions_hold
#print axioms sink_sizeOf_S1Carry_holds
#print axioms sink_offsetOf_LoadsError_holds

end Zjson.Theory.ZigSubset.SourceClosure
