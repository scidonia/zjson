/-
`EndPostData` derived from the public key-cache-aware `Fused.end` contract.

The source denotation `FusedEndDenotes` branches all project through
`Fused_end_contract_kc` instantiated at the receiver's key-cache ids.
-/
import Zjson.ParserProof.FusedRefinement.ParserDomInvContracts
import Zjson.MemoryBridge.FusedDomEndContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-- Every source-denoted `Fused.end` outcome carries the post-state data
needed to lift it to `ParserInv`, including the combined tracked and
key-cache ownership bound and the error-frame disjointness of the cache ids. -/
theorem endPostData_of_denotes {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) (isObject : Bool)
    (out : FusedEndResult)
    (hden : FusedEndDenotes S A E s.mem s.snk isObject out) :
    EndPostData S s out := by
  have h := Fused_end_contract_kc (S := S) (A := A) (E := E)
    (m := s.mem) (st := s.snk) isObject hA hL hinv.dom
    s.keyCache.ids hinv.combinedOwned hinv.keyCacheValid.err_disjoint
    out hden
  cases out with
  | ok st' m' =>
      obtain ⟨_, hdom, hmulti, hcomb, hdisj⟩ := h
      exact ⟨hdom, hmulti, hcomb, hdisj⟩
  | error e st' m' =>
      obtain ⟨_, _, hdom, hmulti, hcomb, hdisj⟩ := h
      exact ⟨hdom, hmulti, hcomb, hdisj⟩

/-- Depth-zero branch wrapper. -/
theorem endPostData_depthBad {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) (isObject : Bool)
    (hf : s.snk.base.frames = []) :
    EndPostData S s (.error .badTape s.snk s.mem) :=
  endPostData_badTape_self hinv

/-- Frame-mismatch branch wrapper. -/
theorem endPostData_frameMismatch {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) (isObject : Bool)
    (rest : List FusedFrame) (f : FusedFrame)
    (hf : s.snk.base.frames = rest ++ [f])
    (hne : f.isObject ≠ isObject) :
    EndPostData S s (.error .badTape s.snk s.mem) :=
  endPostData_badTape_self hinv

/-- Odd-object branch `EndPostData`. -/
theorem endPostData_oddObject {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) (isObject : Bool)
    (rest : List FusedFrame) (f : FusedFrame)
    (hf : s.snk.base.frames = rest ++ [f])
    (hmatch : f.isObject = isObject) (hisObj : f.isObject = true)
    (hfailed : f.failed = false)
    (hodd : (s.snk.base.refs.stack.length - f.start) % 2 ≠ 0) :
    EndPostData S s (.error .badTape (popLastFrame s.snk) s.mem) :=
  endPostData_of_denotes hA hL hinv isObject _
    (FusedEndDenotes.oddObject rest f hf hmatch hisObj hfailed hodd)

/-- Failed-frame branch `EndPostData`. -/
theorem endPostData_frameFailed {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) (isObject : Bool)
    (rest : List FusedFrame) (f : FusedFrame)
    (hf : s.snk.base.frames = rest ++ [f])
    (hmatch : f.isObject = isObject) (hfailed : f.failed = true)
    (hready : ReleaseReady s.snk.base.refs.inv
      (rangeIds s.snk.base.refs.stack f.start
        (s.snk.base.refs.stack.length - f.start))) :
    EndPostData S s
      (FusedEndResult.ofPush
        (FusedPushDenotes A E s.mem
          (fusedReleaseTruncate (popLastFrame s.snk) f.start
            (s.snk.base.refs.stack.length - f.start)) none)) :=
  endPostData_of_denotes hA hL hinv isObject _
    (FusedEndDenotes.frameFailed rest f hf hmatch hfailed hready)

/-- List-success branch `EndPostData`. -/
theorem endPostData_listOk {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) (isObject : Bool)
    (rest : List FusedFrame) (f : FusedFrame) (l : ObjId) (t : Invocation)
    (hf : s.snk.base.frames = rest ++ [f])
    (hobj : f.isObject = false) (hisObj : isObject = false)
    (hfailed : f.failed = false)
    (hden : FusedBuildListDenotes E (popLastFrame s.snk).base f.start
      (s.snk.base.refs.stack.length - f.start) (.newRef l) t) :
    EndPostData S s
      (FusedEndResult.ofPush
        (FusedPushDenotes A E s.mem
          (fusedBuildPre (popLastFrame s.snk) t f.start) (some l))) :=
  endPostData_of_denotes hA hL hinv isObject _
    (FusedEndDenotes.listOk rest f l t hf hobj hisObj hfailed hden)

/-- List-failure branch `EndPostData`. -/
theorem endPostData_listFail {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) (isObject : Bool)
    (rest : List FusedFrame) (f : FusedFrame) (t : Invocation)
    (hf : s.snk.base.frames = rest ++ [f])
    (hobj : f.isObject = false) (hisObj : isObject = false)
    (hfailed : f.failed = false)
    (hden : FusedBuildListDenotes E (popLastFrame s.snk).base f.start
      (s.snk.base.refs.stack.length - f.start) .null t)
    (hready : ReleaseReady t
      (rangeIds s.snk.base.refs.stack f.start
        (s.snk.base.refs.stack.length - f.start))) :
    EndPostData S s
      (FusedEndResult.ofPush
        (FusedPushDenotes A E s.mem
          (fusedReleaseTruncate (fusedListFailNote s.snk t) f.start
            (s.snk.base.refs.stack.length - f.start)) none)) :=
  endPostData_of_denotes hA hL hinv isObject _
    (FusedEndDenotes.listFail rest f t hf hobj hisObj hfailed hden hready)

/-- Dict-success branch `EndPostData`. -/
theorem endPostData_dictOk {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) (isObject : Bool)
    (rest : List FusedFrame) (f : FusedFrame) (d : ObjId) (t : Invocation)
    (outSlots : List (Option ObjId))
    (hf : s.snk.base.frames = rest ++ [f])
    (hobj : f.isObject = true) (hisObj : isObject = true)
    (hfailed : f.failed = false)
    (heven : (s.snk.base.refs.stack.length - f.start) % 2 = 0)
    (hden : FusedBuildDictDenotes S E (popLastFrame s.snk).base f.start
      ((s.snk.base.refs.stack.length - f.start) / 2) (.newRef d) t outSlots)
    (houtlen : outSlots.length = s.snk.base.refs.stack.length - f.start) :
    EndPostData S s
      (FusedEndResult.ofPush
        (FusedPushDenotes A E s.mem
          (fusedBuildPre (popLastFrame s.snk) t f.start) (some d))) :=
  endPostData_of_denotes hA hL hinv isObject _
    (FusedEndDenotes.dictOk rest f d t outSlots hf hobj hisObj hfailed heven
      hden houtlen)

/-- Dict-failure branch `EndPostData`. -/
theorem endPostData_dictFail {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) (isObject : Bool)
    (rest : List FusedFrame) (f : FusedFrame) (t : Invocation)
    (outSlots : List (Option ObjId))
    (hf : s.snk.base.frames = rest ++ [f])
    (hobj : f.isObject = true) (hisObj : isObject = true)
    (hfailed : f.failed = false)
    (heven : (s.snk.base.refs.stack.length - f.start) % 2 = 0)
    (hden : FusedBuildDictDenotes S E (popLastFrame s.snk).base f.start
      ((s.snk.base.refs.stack.length - f.start) / 2) .null t outSlots)
    (houtlen : outSlots.length = s.snk.base.refs.stack.length - f.start)
    (hready : ReleaseReady t
      (rangeIds (s.snk.base.refs.stack.take f.start ++ outSlots) f.start
        (s.snk.base.refs.stack.length - f.start))) :
    EndPostData S s
      (FusedEndResult.ofPush
        (FusedPushDenotes A E s.mem
          (fusedReleaseTruncate (fusedDictFailNote s.snk t f.start outSlots)
            f.start (s.snk.base.refs.stack.length - f.start)) none)) :=
  endPostData_of_denotes hA hL hinv isObject _
    (FusedEndDenotes.dictFail rest f t outSlots hf hobj hisObj hfailed heven
      hden houtlen hready)

/-- Explicit `noMemory` outcome `EndPostData`. -/
theorem endPostData_noMemory {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) (isObject : Bool)
    {st' : FusedDomState} {m' : Mem}
    (hden : FusedEndDenotes S A E s.mem s.snk isObject
      (.error .noMemory st' m')) :
    EndPostData S s (.error .noMemory st' m') :=
  endPostData_of_denotes hA hL hinv isObject (.error .noMemory st' m') hden

end Zjson.ParserProof.FusedRefinement
