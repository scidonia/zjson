/-
The Z0 program for the shipped `Options.fromBits`
(`python/src/zigolean_dumps.zig:48-64`, method at `55-63`). The function reads
the five module-level `u64` mask constants and returns an `Options` struct
literal whose bool fields are `(bits & opt_*) != 0`. `Encoded.lean` checks
that parsing the exact source slice with the repository parser and encoding
its AST yields this program; source text and the recorded line range are
checked in `SourceClosure.Checks`, and the recorded digest is verified out of
band. Actual-Zig compiler fidelity remains outside the model.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
import Zjson.Theory.ZigSubset.Encoder.OptionsSource
import Zjson.Python.Dumps

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.Encoder

/-- A source span used by the transcribed nodes. -/
private def srcSpan (a b : Nat) : Span := ⟨a, b⟩

private abbrev s100 : Span := srcSpan 0 100
private abbrev s1 : Span := srcSpan 0 1

/-- The `Options` struct type: five `bool` fields in source order. -/
def optionsTy : Ty :=
  .strct "Options" false
    [("indent_2", .bool), ("non_str_keys", .bool), ("sort_keys", .bool),
     ("strict_integer", .bool), ("append_newline", .bool)]

/-- The five shipped `OPT_*` masks as scalar `u64` globals. -/
def optIndent2Global : GlobalDecl := ⟨"opt_indent_2", Ty.u64, 1⟩
def optNonStrKeysGlobal : GlobalDecl := ⟨"opt_non_str_keys", Ty.u64, 4⟩
def optSortKeysGlobal : GlobalDecl := ⟨"opt_sort_keys", Ty.u64, 32⟩
def optStrictIntegerGlobal : GlobalDecl := ⟨"opt_strict_integer", Ty.u64, 64⟩
def optAppendNewlineGlobal : GlobalDecl := ⟨"opt_append_newline", Ty.u64, 1024⟩

/-- The mask table of `optionsFromBitsProgram`. -/
def maskGlobals : List GlobalDecl :=
  [ optIndent2Global, optNonStrKeysGlobal, optSortKeysGlobal,
    optStrictIntegerGlobal, optAppendNewlineGlobal ]

/-- One `Options` field initializer: `(bits & glob) != 0`. -/
private def maskField (field glob : String) : String × Expr :=
  let s := srcSpan 0 1
  (field,
    .binop s .bool .ne
      (.binop s Ty.u64 .bitAnd
        (.local s 0 Ty.u64)
        (.comptimeConst s Ty.u64 glob))
      (.intLit s Ty.u64 0))

/-- `fromBits(bits: u64) Options` transcribed to Z0. -/
def fromBitsFunc : Func :=
  let s := srcSpan 0 100
  { span := s
    id := 0
    params := [⟨srcSpan 0 8, 0, Ty.u64⟩]
    ret := optionsTy
    body :=
      .ret s
        (.structLit s optionsTy
          [ maskField "indent_2" "opt_indent_2",
            maskField "non_str_keys" "opt_non_str_keys",
            maskField "sort_keys" "opt_sort_keys",
            maskField "strict_integer" "opt_strict_integer",
            maskField "append_newline" "opt_append_newline" ]) }

/-- The complete Z0 program for `Options.fromBits`. -/
def optionsFromBitsProgram : Program :=
  { funcs := [fromBitsFunc]
    externs := []
    asserts := []
    entry := 0
    layout := []
    globals := maskGlobals }

/-- Read the five named bool fields of the returned `Options` struct value.
Any other value or field shape returns `none`. -/
def decodeSourceOptions : Val → Option SourceOptions
  | .strct _ fields =>
      match lookupPair? fields "indent_2",
            lookupPair? fields "non_str_keys",
            lookupPair? fields "sort_keys",
            lookupPair? fields "strict_integer",
            lookupPair? fields "append_newline" with
      | some (.scalar (.bool a)), some (.scalar (.bool b)),
        some (.scalar (.bool c)), some (.scalar (.bool d)),
        some (.scalar (.bool e)) =>
          some { indent2 := a, nonStrKeys := b, sortKeys := c,
                 strictInteger := d, appendNewline := e }
      | _, _, _, _, _ => none
  | _ => none

/-- The transcribed program is admitted by `Program.wf`. -/
theorem optionsFromBits_program_wf :
    optionsFromBitsProgram.wf = true := by
  decide

private theorem ofIntAt_u64 (n : Nat) (hn : n < 2 ^ 64) :
    Val.ofIntAt? Ty.u64 n = some (.scalar (.int false 64 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, hn]

private theorem val_int_eq_decide64 (w x y : Nat) :
    (Val.scalar (.int false w x) == Val.scalar (.int false w y)) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h
    have hrefl : (Val.scalar (.int false w x) == Val.scalar (.int false w x)) = true := by
      change Val.eq (Val.scalar (.int false w x))
        (Val.scalar (.int false w x)) = true
      exact Val.eq_refl _
    rw [hrefl]
    simp
  · have hvalne : Val.scalar (.int false w x) ≠ Val.scalar (.int false w y) := by
      intro hq
      injection hq with hsv
      injection hsv with _ _ hxy
      exact h hxy
    have hfalse : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) = false := by
      cases hb : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) with
      | false => rfl
      | true => exact absurd (Val.eq_sound hb) hvalne
    rw [hfalse, decide_eq_false h]

private theorem val_int_ne_eq64 (w x y : Nat) :
    (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      (x != y) := by
  have hrewrite :
      (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
        !(Val.scalar (.int false w x) == Val.scalar (.int false w y)) := rfl
  rw [hrewrite, val_int_eq_decide64]
  by_cases h : x = y
  · subst h
    simp
  · have hb : (x != y) = true := by simp [bne_iff_ne, h]
    rw [hb]
    simp [h]

private theorem evalBin_bitAnd_u64 (a b : Nat) :
    evalBin .bitAnd (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a &&& b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_ne_u64 (a b : Nat) :
    evalBin .ne (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.bool (a != b))) := by
  simp [evalBin, val_int_ne_eq64]

private theorem eval_maskField_run
    (p : Program) (o : ExternOracle) (N : Nat) (st : State)
    (field glob : String) (bits m : Nat)
    (hLocal : runTask p o (N + 1) (.expr st (.local s1 0 Ty.u64))
        = .ev (.ok (.scalar (.int false 64 bits)) st))
    (hComp : runTask p o (N + 1) (.expr st (.comptimeConst s1 Ty.u64 glob))
        = .ev (.ok (.scalar (.int false 64 m)) st))
    (hZero : runTask p o (N + 2) (.expr st (.intLit s1 Ty.u64 0))
        = .ev (.ok (.scalar (.int false 64 0)) st)) :
    runTask p o (N + 3) (.expr st (maskField field glob).2) =
      .ev (.ok (.scalar (.bool ((bits &&& m) != 0))) st) := by
  have hmf : (maskField field glob).2 =
      .binop s1 .bool .ne
        (.binop s1 Ty.u64 .bitAnd
          (.local s1 0 Ty.u64) (.comptimeConst s1 Ty.u64 glob))
        (.intLit s1 Ty.u64 0) := rfl
  rw [hmf]
  have hAnd : runTask p o (N + 2) (.expr st
      (.binop s1 Ty.u64 .bitAnd
        (.local s1 0 Ty.u64) (.comptimeConst s1 Ty.u64 glob))) =
      .ev (.ok (.scalar (.int false 64 (bits &&& m))) st) :=
    runTask_expr_binop p o (N + 1) st s1 Ty.u64 .bitAnd
      (.local s1 0 Ty.u64) (.comptimeConst s1 Ty.u64 glob)
      (.scalar (.int false 64 bits)) (.scalar (.int false 64 m))
      (.scalar (.int false 64 (bits &&& m))) hLocal hComp
      (evalBin_bitAnd_u64 bits m)
  exact runTask_expr_binop p o (N + 2) st s1 .bool .ne
    (.binop s1 Ty.u64 .bitAnd
      (.local s1 0 Ty.u64) (.comptimeConst s1 Ty.u64 glob))
    (.intLit s1 Ty.u64 0)
    (.scalar (.int false 64 (bits &&& m))) (.scalar (.int false 64 0))
    (.scalar (.bool ((bits &&& m) != 0))) hAnd hZero
    (evalBin_ne_u64 (bits &&& m) 0)

/-- The transcribed program denotes the source option record and the D1 model
record for every `u64` bit word. -/
theorem optionsFromBits_program_denotation (bits : Nat) (hb : bits < 2 ^ 64) :
    ∃ v st, runRaw optionsFromBitsProgram ExternOracle.never 32
        [Val.scalar (.int false 64 bits)] = .ok v st ∧
      decodeSourceOptions v = some (SourceOptions.fromBits bits) ∧
      (decodeSourceOptions v).map SourceOptions.toModel =
        some (Zjson.Python.Dumps.Options.ofBits bits) := by
  let p : Program := optionsFromBitsProgram
  let o : ExternOracle := ExternOracle.never
  let vbits : Val := .scalar (.int false 64 bits)
  let penv : Env := Env.ofParams fromBitsFunc.params [vbits]
  let stP : State := { initialState with env := penv, defers := [] }
  have hlookup : Env.lookup stP.env 0 = some ⟨0, vbits, .const⟩ := by
    simp [stP, penv, fromBitsFunc, Env.ofParams, Env.lookup]
  let zeroVal : Val := .scalar (.int false 64 0)
  have hZeroVal : Val.ofIntAt? Ty.u64 0 = some zeroVal := by
    change Val.ofIntAt? Ty.u64 0 = some (.scalar (.int false 64 0))
    exact ofIntAt_u64 0 (by decide)
  let f1 : String × Expr := maskField "indent_2" "opt_indent_2"
  let f2 : String × Expr := maskField "non_str_keys" "opt_non_str_keys"
  let f3 : String × Expr := maskField "sort_keys" "opt_sort_keys"
  let f4 : String × Expr := maskField "strict_integer" "opt_strict_integer"
  let f5 : String × Expr := maskField "append_newline" "opt_append_newline"
  let fields : List (String × Expr) := [f1, f2, f3, f4, f5]
  have hbodyExpr : fromBitsFunc.body =
      .ret s100 (.structLit s100 optionsTy fields) := rfl
  have hFind1 : optionsFromBitsProgram.globals.find?
      (fun d => d.name == "opt_indent_2") = some optIndent2Global := by
    simp [optionsFromBitsProgram, maskGlobals, optIndent2Global]
  have hFind2 : optionsFromBitsProgram.globals.find?
      (fun d => d.name == "opt_non_str_keys") = some optNonStrKeysGlobal := by
    simp [optionsFromBitsProgram, maskGlobals, optIndent2Global, optNonStrKeysGlobal]
  have hFind3 : optionsFromBitsProgram.globals.find?
      (fun d => d.name == "opt_sort_keys") = some optSortKeysGlobal := by
    simp [optionsFromBitsProgram, maskGlobals, optIndent2Global, optNonStrKeysGlobal,
      optSortKeysGlobal]
  have hFind4 : optionsFromBitsProgram.globals.find?
      (fun d => d.name == "opt_strict_integer") = some optStrictIntegerGlobal := by
    simp [optionsFromBitsProgram, maskGlobals, optIndent2Global, optNonStrKeysGlobal,
      optSortKeysGlobal, optStrictIntegerGlobal]
  have hFind5 : optionsFromBitsProgram.globals.find?
      (fun d => d.name == "opt_append_newline") = some optAppendNewlineGlobal := by
    simp [optionsFromBitsProgram, maskGlobals, optIndent2Global, optNonStrKeysGlobal,
      optSortKeysGlobal, optStrictIntegerGlobal, optAppendNewlineGlobal]
  have hVal1 : Val.ofIntAt? optIndent2Global.ty optIndent2Global.value =
      some (.scalar (.int false 64 1)) := ofIntAt_u64 1 (by decide)
  have hVal2 : Val.ofIntAt? optNonStrKeysGlobal.ty optNonStrKeysGlobal.value =
      some (.scalar (.int false 64 4)) := ofIntAt_u64 4 (by decide)
  have hVal3 : Val.ofIntAt? optSortKeysGlobal.ty optSortKeysGlobal.value =
      some (.scalar (.int false 64 32)) := ofIntAt_u64 32 (by decide)
  have hVal4 : Val.ofIntAt? optStrictIntegerGlobal.ty optStrictIntegerGlobal.value =
      some (.scalar (.int false 64 64)) := ofIntAt_u64 64 (by decide)
  have hVal5 : Val.ofIntAt? optAppendNewlineGlobal.ty optAppendNewlineGlobal.value =
      some (.scalar (.int false 64 1024)) := ofIntAt_u64 1024 (by decide)
  let v1 : Val := .scalar (.bool ((bits &&& 1) != 0))
  let v2 : Val := .scalar (.bool ((bits &&& 4) != 0))
  let v3 : Val := .scalar (.bool ((bits &&& 32) != 0))
  let v4 : Val := .scalar (.bool ((bits &&& 64) != 0))
  let v5 : Val := .scalar (.bool ((bits &&& 1024) != 0))
  let vs : List Val := [v1, v2, v3, v4, v5]
  have hF1 : runTask p o 27 (.expr stP f1.2) = .ev (.ok v1 stP) :=
    eval_maskField_run p o 24 stP "indent_2" "opt_indent_2" bits 1
      (runTask_expr_local p o 24 stP s1 0 Ty.u64 ⟨0, vbits, .const⟩ hlookup)
      (comptimeConst_eval_global p o 24 stP s1 Ty.u64 "opt_indent_2"
        optIndent2Global (.scalar (.int false 64 1)) hFind1 rfl hVal1)
      (runTask_expr_intLit p o 25 stP s1 Ty.u64 0 zeroVal hZeroVal)
  have hF2 : runTask p o 26 (.expr stP f2.2) = .ev (.ok v2 stP) :=
    eval_maskField_run p o 23 stP "non_str_keys" "opt_non_str_keys" bits 4
      (runTask_expr_local p o 23 stP s1 0 Ty.u64 ⟨0, vbits, .const⟩ hlookup)
      (comptimeConst_eval_global p o 23 stP s1 Ty.u64 "opt_non_str_keys"
        optNonStrKeysGlobal (.scalar (.int false 64 4)) hFind2 rfl hVal2)
      (runTask_expr_intLit p o 24 stP s1 Ty.u64 0 zeroVal hZeroVal)
  have hF3 : runTask p o 25 (.expr stP f3.2) = .ev (.ok v3 stP) :=
    eval_maskField_run p o 22 stP "sort_keys" "opt_sort_keys" bits 32
      (runTask_expr_local p o 22 stP s1 0 Ty.u64 ⟨0, vbits, .const⟩ hlookup)
      (comptimeConst_eval_global p o 22 stP s1 Ty.u64 "opt_sort_keys"
        optSortKeysGlobal (.scalar (.int false 64 32)) hFind3 rfl hVal3)
      (runTask_expr_intLit p o 23 stP s1 Ty.u64 0 zeroVal hZeroVal)
  have hF4 : runTask p o 24 (.expr stP f4.2) = .ev (.ok v4 stP) :=
    eval_maskField_run p o 21 stP "strict_integer" "opt_strict_integer" bits 64
      (runTask_expr_local p o 21 stP s1 0 Ty.u64 ⟨0, vbits, .const⟩ hlookup)
      (comptimeConst_eval_global p o 21 stP s1 Ty.u64 "opt_strict_integer"
        optStrictIntegerGlobal (.scalar (.int false 64 64)) hFind4 rfl hVal4)
      (runTask_expr_intLit p o 22 stP s1 Ty.u64 0 zeroVal hZeroVal)
  have hF5 : runTask p o 23 (.expr stP f5.2) = .ev (.ok v5 stP) :=
    eval_maskField_run p o 20 stP "append_newline" "opt_append_newline" bits 1024
      (runTask_expr_local p o 20 stP s1 0 Ty.u64 ⟨0, vbits, .const⟩ hlookup)
      (comptimeConst_eval_global p o 20 stP s1 Ty.u64 "opt_append_newline"
        optAppendNewlineGlobal (.scalar (.int false 64 1024)) hFind5 rfl hVal5)
      (runTask_expr_intLit p o 21 stP s1 Ty.u64 0 zeroVal hZeroVal)
  have hArgs0 : runTask p o 23 (.args stP []) = .evArgs (.ok [] stP) :=
    runTask_args_nil p o 22 stP
  have hArgs5 : runTask p o 24 (.args stP [f5.2]) =
      .evArgs (.ok [v5] stP) :=
    runTask_args_cons p o 23 stP f5.2 [] v5 stP [] stP hF5 hArgs0
  have hArgs45 : runTask p o 25 (.args stP [f4.2, f5.2]) =
      .evArgs (.ok [v4, v5] stP) :=
    runTask_args_cons p o 24 stP f4.2 [f5.2] v4 stP [v5] stP hF4 hArgs5
  have hArgs345 : runTask p o 26 (.args stP [f3.2, f4.2, f5.2]) =
      .evArgs (.ok [v3, v4, v5] stP) :=
    runTask_args_cons p o 25 stP f3.2 [f4.2, f5.2] v3 stP [v4, v5] stP
      hF3 hArgs45
  have hArgs2345 : runTask p o 27 (.args stP [f2.2, f3.2, f4.2, f5.2]) =
      .evArgs (.ok [v2, v3, v4, v5] stP) :=
    runTask_args_cons p o 26 stP f2.2 [f3.2, f4.2, f5.2] v2 stP
      [v3, v4, v5] stP hF2 hArgs345
  have hArgs12345 : runTask p o 28
      (.args stP [f1.2, f2.2, f3.2, f4.2, f5.2]) =
      .evArgs (.ok vs stP) :=
    runTask_args_cons p o 27 stP f1.2 [f2.2, f3.2, f4.2, f5.2] v1 stP
      [v2, v3, v4, v5] stP hF1 hArgs2345
  let vStruct : Val :=
    .strct optionsTy ((fields.map (fun (n, _) => n)).zip vs)
  have hStruct : runTask p o 29
      (.expr stP (.structLit s100 optionsTy fields)) =
      .ev (.ok vStruct stP) := by
    have h := runTask_expr_structLit p o 28 stP s100 optionsTy fields vs stP
      (by simpa [fields, vs] using hArgs12345)
    simpa [vStruct] using h
  have hRet30 : runTask p o 30
      (.stmt stP (.ret s100 (.structLit s100 optionsTy fields))) =
      .ex (.returned vStruct stP) :=
    runTask_stmt_ret p o 29 stP s100 (.structLit s100 optionsTy fields)
      vStruct stP hStruct
  have hBlock31 : runTask p o 31
      (.stmt stP (Stmt.block fromBitsFunc.span fromBitsFunc.body)) =
      .ex (.returned vStruct stP) := by
    have hb : runTask p o 30
        (.stmt { stP with defers := [] } fromBitsFunc.body) =
        .ex (.returned vStruct stP) := by
      rw [hbodyExpr]
      exact hRet30
    have hd : stP.defers = [] := rfl
    have hres := runTask_stmt_block_returned p o 29 stP fromBitsFunc.span
      fromBitsFunc.body vStruct stP hb hd
    simpa [stP] using hres
  have hCall32 : runTask p o 32 (.call 0 [vbits] initialState) =
      .run (.ok vStruct
        { stP with env := initialState.env, defers := initialState.defers }) := by
    have hfunc : p.func? 0 = some fromBitsFunc := by
      simp [p, optionsFromBitsProgram, fromBitsFunc, Program.func?]
    have hlen : [vbits].length = fromBitsFunc.params.length := by
      simp [fromBitsFunc]
    have hty : vStruct.hasTy fromBitsFunc.ret = true := by
      simp [vStruct, Val.hasTy, Val.ty?, fromBitsFunc, optionsTy, ty_beq_self]
    exact runTask_call_returned p o 31 0 [vbits] initialState
      fromBitsFunc vStruct stP hfunc hlen (by simpa [stP] using hBlock31) hty
  have hrun : runRaw optionsFromBitsProgram ExternOracle.never 32 [vbits] =
      .ok vStruct
        { stP with env := initialState.env, defers := initialState.defers } := by
    have hentry : optionsFromBitsProgram.entry = 0 := rfl
    have hCall32' : runTask optionsFromBitsProgram ExternOracle.never 32
        (.call 0 [vbits] initialState) =
        .run (.ok vStruct
          { stP with env := initialState.env, defers := initialState.defers }) := by
      simpa [p, o] using hCall32
    simp only [runRaw, call, hentry]
    rw [hCall32']
    rfl
  have hDecode : decodeSourceOptions vStruct =
      some (SourceOptions.fromBits bits) := by
    have hv : vStruct =
        .strct optionsTy
          [("indent_2", v1), ("non_str_keys", v2), ("sort_keys", v3),
           ("strict_integer", v4), ("append_newline", v5)] := rfl
    rw [hv]
    simp [decodeSourceOptions, lookupPair?, SourceOptions.fromBits,
      optIndent2, optNonStrKeys, optSortKeys, optStrictInteger,
      optAppendNewline, v1, v2, v3, v4, v5]
  refine ⟨vStruct,
    { stP with env := initialState.env, defers := initialState.defers },
    hrun, hDecode, ?_⟩
  rw [hDecode]
  simpa using congrArg some (sourceOptions_fromBits_refines bits)

end Zjson.Theory.ZigSubset.SourceClosure
