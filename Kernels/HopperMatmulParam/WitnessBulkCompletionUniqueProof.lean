import Kernels.HopperMatmulParam.WitnessBulkCompletionSlotProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_bulk_completion_unique
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (issue first last : Nat)
    (left : (w.graph (matrixObserved p profile initial a b pre)).bulkCompleteTxOf issue first)
    (right : (w.graph (matrixObserved p profile initial a b pre)).bulkCompleteTxOf issue last) : first = last := by
  let e := matrixObserved p profile initial a b pre
  let g := w.graph e
  obtain ⟨lp,lr,la,lb,lc,lIssue,lCompletion,lEffect,lControl,lAddress,lOperation,lSemantics,lScope⟩ := left
  obtain ⟨rp,rr,ra,rb,rc,rIssue,rCompletion,rEffect,rControl,rAddress,rOperation,rSemantics,rScope⟩ := right
  have issueRecords := congrArg Prod.snd (Option.some.inj (lIssue.symm.trans rIssue))
  dsimp only at issueRecords
  subst rr
  have completions := lCompletion.symm.trans rCompletion
  cases completions
  obtain ⟨lep,ler,leftEvent,leftIssue,leftHere,leftIdentity⟩ := lEffect
  obtain ⟨rep,rer,rightEvent,rightIssue,rightHere,rightIdentity⟩ := rEffect
  have leftRecord := congrArg Prod.snd (Option.some.inj (leftIssue.symm.trans lIssue))
  have rightRecord := congrArg Prod.snd (Option.some.inj (rightIssue.symm.trans lIssue))
  dsimp only at leftRecord rightRecord
  rw [leftRecord] at leftIdentity
  rw [rightRecord] at rightIdentity
  obtain ⟨leftActual,leftThread,leftClock,leftAgent,leftActualHere,leftOrigin⟩ :=
    matrix_complete_tx_fixed_slot p profile initial a b pre w first lc lb lControl lOperation
  obtain ⟨rightActual,rightThread,rightClock,rightAgent,rightActualHere,rightOrigin⟩ :=
    matrix_complete_tx_fixed_slot p profile initial a b pre w last rc lb rControl rOperation
  have leftEq := Option.some.inj (leftActualHere.symm.trans leftHere)
  have rightEq := Option.some.inj (rightActualHere.symm.trans rightHere)
  rw [leftEq] at leftOrigin
  rw [rightEq] at rightOrigin
  have leftTag : (⟨leftThread,leftClock,leftAgent⟩:AsyncIdentity) = lr.identity := by
    simpa only [leftOrigin,EventOrigin.asyncIdentity?,Option.some.injEq] using leftIdentity
  have rightTag : (⟨rightThread,rightClock,rightAgent⟩:AsyncIdentity) = lr.identity := by
    simpa only [rightOrigin,EventOrigin.asyncIdentity?,Option.some.injEq] using rightIdentity
  have tags := leftTag.trans rightTag.symm
  injection tags with owners clocks agents
  subst rightThread
  subst rightClock
  subst rightAgent
  exact graph_source_unique_async_origins p profile initial a b pre e
    (matrix_observed_complete p profile initial a b pre) w
    first last leftEvent rightEvent leftThread leftClock leftAgent (lb+1)
    leftHere rightHere leftOrigin rightOrigin

#print axioms matrix_bulk_completion_unique
end HopperMatmulParam.Witness
