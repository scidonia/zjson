/-
Concrete depth-limit witness reduction for `sink.materializeWith`.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkMaterializeWitnessData
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
namespace Zjson.ParserProof.FusedRefinement
open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (PtrDesc AllocId Ty)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure
set_option maxHeartbeats 950000

private theorem sinkDeepMatchOk (raw0 : Ptr) (mStaged0 : Mem)
    (F : Ptr -> Mem -> SinkMaterializeWithResult) :
    (match (Except.ok (raw0, mStaged0) : Except Fail (Ptr × Mem)) with
     | .error _ => .fail .noMemory
     | .ok (raw, mStaged) => F raw mStaged) = F raw0 mStaged0 := by
  rfl

private theorem sinkDeepGuardFalse
    {S : Singletons} {E : Env} (ext : SinkMaterializeExternOps S E)
    (pbytes : Nat -> UInt8) (n nblk : Nat)
    (X Y : SinkMaterializeWithResult)
    (h : ((!(Nat.land (sinkBlockLoop ext (sinkWindowBody pbytes n) n).ascii_or
          0x80 == 0)) &&
        (decide (ext.utf8 (sinkWindowBody pbytes n) n 0 ≠ 0) ||
          !(utf8TailCompleteModel (sinkWindowBody pbytes n) n))) = false) :
    (let pbytes' := pbytes
     let nblk' := nblk
     let window := sinkStagedWindowView pbytes' n
     let winBytes := sinkWindowBody pbytes' n
     let blocks := sinkBlockLoop ext winBytes n
     let _table := sinkEnsureEntryTableState
     let auto := ext.entry_auto blocks.ent 0 nblk' (fun _ => 0) 0
     let k := auto.k
     let ep0 := auto.ep
     let asciiDoc : Bool := Nat.land blocks.ascii_or 0x80 == 0
     let utf8Bad : Bool :=
       decide (ext.utf8 winBytes n 0 ≠ 0) ||
         !(utf8TailCompleteModel winBytes n)
     if (!asciiDoc) && utf8Bad then X else Y) = Y := by
  dsimp only
  rw [h]
  rfl

theorem sinkWitnessDeepShape :
    sinkWitnessValueShape
      (sinkWitnessDefault (sinkWitnessDeepDoc 1300) 2600
        sinkWitnessSinkOps sinkWitnessDeepExternOps)
      sinkStatusDepthExceeded 0 1024 = true := by
  have hsrc : ∃ m', sinkWitnessDefault (sinkWitnessDeepDoc 1300) 2600
      sinkWitnessSinkOps sinkWitnessDeepExternOps =
      .value none m' sinkStatusDepthExceeded sinkRejectNone 1024 := by
    -- Structural reduction of the deep source branch, leaving only the
      -- walk-result facts supplied by `sinkWitnessDeepWalk_limit`.
    let pbytes := sinkDocumentBytes sinkWitnessDoc
      (sinkWitnessMem (sinkWitnessDeepDoc 1300))
    let win := sinkWindowBody pbytes 2600
    let blocks := sinkBlockLoop sinkWitnessDeepExternOps win 2600
    have hwin : win = sinkWitnessDeepWin := sinkWitnessDeepWindowBody
    have hblk_ascii : Nat.land blocks.ascii_or 0x80 = 0 := by
      have hb := sinkWitnessDeepBlocks
      rw [<- hwin] at hb
      dsimp only at hb
      exact hb.2
    have hblk_nxp : blocks.nxp = 0 := by
      have hb := sinkWitnessDeepBlocks
      rw [<- hwin] at hb
      dsimp only at hb
      exact hb.1
    have hascii : (Nat.land blocks.ascii_or 0x80 == 0) = true := by
      rw [hblk_ascii]; rfl
    have hanyhi : ((!(Nat.land blocks.ascii_or 0x80 == 0)) &&
        hasNoncharByteModel pbytes 2600) = false := by
      rw [hascii]; rfl
    have hdispatch : sinkWalkDispatch blocks.nxp
        ((!(Nat.land blocks.ascii_or 0x80 == 0)) &&
          hasNoncharByteModel pbytes 2600) = (true, false) := by
      rw [hblk_nxp, hanyhi]; rfl
    have hentry : sinkWitnessDeepExternOps.entry_auto blocks.ent 0
        (sinkNblk 2600) (fun _ => 0) 0 =
        { k := 1025, ep := fun j => if j < 1025 then j else 0 } :=
      sinkWitnessDeepEntryAuto blocks.ent 0 (sinkNblk 2600)
    have hep : sinkWriteSentinels
        (sinkWitnessDeepExternOps.entry_auto blocks.ent 0
          (sinkNblk 2600) (fun _ => 0) 0).ep
        (sinkWitnessDeepExternOps.entry_auto blocks.ent 0
          (sinkNblk 2600) (fun _ => 0) 0).k 2600 =
        sinkWitnessDeepEp := by
      rw [hentry]
      unfold sinkWitnessDeepEp
      exact sinkWitnessDeepSentinels
    have hIT : ¬ (2600 > sinkMaxInput ∨ 2600 > sinkInputBound) := by decide
    have hbom : ¬ (2600 ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧
        pbytes 2 = 0xBF) := by
      simp only [pbytes, sinkWitnessDeepDocumentBytes]
      decide
    have hov : ¬ sinkStagingBytes 2600 > maxUsize := by decide
    let m0 := sinkWriteOutcome (sinkWitnessMem (sinkWitnessDeepDoc 1300))
      sinkWitnessOutDesc sinkStatusOk sinkRejectNone 0
    let raw0 : Ptr := (m0.alloc (sinkStagingBytes 2600) .zig).1
    let m1a : Mem := (m0.alloc (sinkStagingBytes 2600) .zig).2
    let mStaged0 : Mem :=
      sinkStageWindow raw0 2600 (sinkDocumentBytes sinkWitnessDoc m0) m1a
    have hstep : sinkStagingStep m1Alloc m0 sinkWitnessDoc 2600 =
        .ok (raw0, mStaged0) := by
      unfold sinkStagingStep m1Alloc
      rw [if_neg hov]
    have hargsEq :
        ({ win := sinkWindowBody (sinkDocumentBytes sinkWitnessDoc
              (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600,
            n := 2600, ep := sinkWitnessDeepEp,
            xp := (sinkBlockLoop sinkWitnessDeepExternOps (sinkWindowBody
              (sinkDocumentBytes sinkWitnessDoc
                (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600).xp,
            nxp := (sinkBlockLoop sinkWitnessDeepExternOps (sinkWindowBody
              (sinkDocumentBytes sinkWitnessDoc
                (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600).nxp,
            any_hi := ((!(Nat.land (sinkBlockLoop sinkWitnessDeepExternOps
              (sinkWindowBody (sinkDocumentBytes sinkWitnessDoc
                (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600).ascii_or
                0x80 == 0)) &&
              hasNoncharByteModel (sinkDocumentBytes sinkWitnessDoc
                (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600),
            max_depth := sinkStagingMaxDepth,
            sink := (sinkWitnessSinkOps.init mStaged0 sinkWitnessDoc 2600).1,
            refuse_reason := 0, refuse_offset := 0,
            sink_error := none } : SinkWalkArgs FusedDomState) =
        sinkWitnessDeepArgs blocks.xp
          (sinkWitnessSinkOps.init mStaged0 sinkWitnessDoc 2600).1 := by
      have hwin_raw : sinkWindowBody (sinkDocumentBytes sinkWitnessDoc
            (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600 =
          sinkWitnessDeepWin := by
        change win = sinkWitnessDeepWin
        exact hwin
      have hnxp_raw : (sinkBlockLoop sinkWitnessDeepExternOps (sinkWindowBody
            (sinkDocumentBytes sinkWitnessDoc
              (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600).nxp = 0 := by
        change blocks.nxp = 0
        exact hblk_nxp
      have hanyhi_raw : ((!(Nat.land (sinkBlockLoop sinkWitnessDeepExternOps
            (sinkWindowBody (sinkDocumentBytes sinkWitnessDoc
              (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600).ascii_or
              0x80 == 0)) &&
          hasNoncharByteModel (sinkDocumentBytes sinkWitnessDoc
            (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) = false := by
        change ((!(Nat.land blocks.ascii_or 0x80 == 0)) &&
          hasNoncharByteModel pbytes 2600) = false
        exact hanyhi
      unfold sinkWitnessDeepArgs
      rw [SinkWalkArgs.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hwin_raw
      · rfl
      · rfl
      · rfl
      · exact hnxp_raw
      · exact hanyhi_raw
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    -- reduce the source model to the walk-limit branch
    unfold sinkWitnessDefault sinkWitnessRun sinkMaterializeWithSource
    dsimp only
    rw [if_neg hIT]
    try dsimp only
    rw [if_neg hbom]
    try dsimp only
    rw [if_neg hov]
    rw [hstep]
    try dsimp only
    -- replace the block/entry/sentinel facts and dispatch
    have hcond : ((!(Nat.land (sinkBlockLoop sinkWitnessDeepExternOps
        (sinkWindowBody (sinkDocumentBytes sinkWitnessDoc
          (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600).ascii_or
          0x80 == 0)) &&
        (decide (sinkWitnessDeepExternOps.utf8 (sinkWindowBody
          (sinkDocumentBytes sinkWitnessDoc
            (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600 0 ≠ 0) ||
          !(utf8TailCompleteModel (sinkWindowBody
            (sinkDocumentBytes sinkWitnessDoc
              (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600))) = false := by
      change ((!(Nat.land blocks.ascii_or 0x80 == 0)) &&
        (decide (sinkWitnessDeepExternOps.utf8 win 2600 0 ≠ 0) ||
          !(utf8TailCompleteModel win 2600))) = false
      have hc : (Nat.land blocks.ascii_or 0x80 == 0) = true := hascii
      rw [hc]
      rfl
    have hcondNe : ((!(Nat.land (sinkBlockLoop sinkWitnessDeepExternOps
        (sinkWindowBody (sinkDocumentBytes sinkWitnessDoc
          (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600).ascii_or
          0x80 == 0)) &&
        (decide (sinkWitnessDeepExternOps.utf8 (sinkWindowBody
          (sinkDocumentBytes sinkWitnessDoc
            (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600 0 ≠ 0) ||
          !(utf8TailCompleteModel (sinkWindowBody
            (sinkDocumentBytes sinkWitnessDoc
              (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600) 2600))) ≠ true :=
      fun htrue => Bool.false_ne_true (hcond.symm.trans htrue)
    refine ⟨?_, ?_⟩
    case refine_2 =>
      refine Eq.trans (if_neg hcondNe) ?_
      have hwalk := sinkWitnessDeepWalk_limit blocks.xp
        (sinkWitnessSinkOps.init mStaged0 sinkWitnessDoc 2600).1
      dsimp only at hwalk
      have hwr1 := hwalk.1
      have hwr2 := hwalk.2.1
      have hwr3 := hwalk.2.2
      have hwr1' : (sinkWalkModel sinkWitnessSinkOps.ops sinkWitnessSinkOps.walkExterns
          sinkWitnessSinkOps.gap true false 1025
          (sinkWitnessDeepArgs blocks.xp
            (sinkWitnessSinkOps.init mStaged0 sinkWitnessDoc 2600).1)).2 =
          swWalkLimit := by
        simpa only [sinkWitnessSinkOps] using hwr1
      have hwr2' : (sinkWalkModel sinkWitnessSinkOps.ops sinkWitnessSinkOps.walkExterns
          sinkWitnessSinkOps.gap true false 1025
          (sinkWitnessDeepArgs blocks.xp
            (sinkWitnessSinkOps.init mStaged0 sinkWitnessDoc 2600).1)).1.err_offset =
          1024 := by
        simpa only [sinkWitnessSinkOps] using hwr2
      have hwr3' : (sinkWalkModel sinkWitnessSinkOps.ops sinkWitnessSinkOps.walkExterns
          sinkWitnessSinkOps.gap true false 1025
          (sinkWitnessDeepArgs blocks.xp
            (sinkWitnessSinkOps.init mStaged0 sinkWitnessDoc 2600).1)).1.err_reason =
          swReasonDepthExceeded := by
        simpa only [sinkWitnessSinkOps] using hwr3
      rw [hdispatch]
      rw [hentry]
      rw [show sinkWriteSentinels (fun j => if j < 1025 then j else 0) 1025 2600 =
          sinkWitnessDeepEp by unfold sinkWitnessDeepEp; exact sinkWitnessDeepSentinels]
      rw [hargsEq]
      rw [hwr1']
      rw [hwr3']
      rw [hwr2']
      rw [if_neg (by decide : ¬ swWalkLimit = swWalkOk)]
      rw [if_neg (by decide : ¬ swWalkLimit = swWalkInvalid)]
      rw [if_pos (by rfl : swWalkLimit = swWalkLimit)]
      rw [if_pos (by rfl : swReasonDepthExceeded = sinkWalkReasonDepthExceeded)]
      dsimp only [sinkDeinitFreeRefuse]
      rfl
  obtain ⟨m', hm'⟩ := hsrc
  rw [hm']
  rfl

end Zjson.ParserProof.FusedRefinement
