import Kernels.HopperMatmulParam.AllSourceTmaCompletionProof
import Kernels.HopperMatmulParam.SourceGenerationBindingProof
import Kernels.HopperMatmulParam.BarrierLifetimeProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Locate the actual implicit completion in the original opaque-object
history. Its primary phase is intentionally retained as a recovered state
field: this theorem does NOT equate it with floor(slice/2). -/
theorem SourceCopyCompletion.history
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (clock : Nat) (stage role : Fin 2)
    (actual : SourceCopyCompletion e w thread clock stage role) :
    ∃ (issue completion index : Nat) (state : MBarrierCounts),
      (w.graph e).asyncIssue? issue=some
        (⟨(geometry p).threadId thread,clock,0,0⟩,
          ⟨⟨(geometry p).threadId thread,clock,0⟩,
            .mbarrier (objectAddress p thread stage) (roleTransferBytes role)⟩) ∧
      (w.graph e).bulkCompleteTxOf issue completion ∧
      ExecutionGraph.mbarrierPosition w.mbarriers (stageObject stage) index completion ∧
      (w.mbarriers.state (stageObject stage) index).active=some state ∧
      (w.mbarriers.state (stageObject stage) index).epoch=0 ∧
      (w.mbarriers.state (stageObject stage) index).apply
        (w.mbarriers.selectedPhase completion)
        (.update (.completeTx (roleTransferBytes role)) none)=
          .ok (w.mbarriers.state (stageObject stage) (index+1)) ∧
      ∀ other,(w.graph e).bulkCompleteTxOf issue other → other=completion := by
  obtain ⟨issue,completion,issueHere,completionHere,own⟩:=actual
  let record : MBarrierRecord:=
    ⟨objectAddress p thread stage,.release,.cluster,.update (.completeTx (roleTransferBytes role)) none⟩
  have recordHere : (w.graph e).mbarrier? completion=some record:=by
    simp only [ExecutionGraph.mbarrier?,completionHere,record]
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers completion record recordHere
  have expectedLayout : (w.graph e).layout (objectAddress p thread stage)=some (stageObject stage):=
    barrier_object_layout p initial thread stage
  have objectEq : object=stageObject stage:=Option.some.inj (layout.symm.trans expectedLayout)
  subst object
  have transition:=constraints.mbarriers.transition (stageObject stage) index completion record position recordHere
  obtain ⟨state,active⟩ : ∃ state,(w.mbarriers.state (stageObject stage) index).active=some state:=by
    cases active : (w.mbarriers.state (stageObject stage) index).active with
    | none=>
      have invalid:=MBarrierLife.uninitialized_update
        (w.mbarriers.state (stageObject stage) index) (w.mbarriers.selectedPhase completion)
        (.completeTx (roleTransferBytes role)) none active
      rw [invalid] at transition
      cases transition
    | some state=>exact ⟨state,rfl⟩
  have inside : index<(w.mbarriers.history (stageObject stage)).length:=
    List.getElem?_eq_some_iff.mp position |>.1
  exact ⟨issue,completion,index,state,issueHere,own,position,active,
    graph_mbarrier_history_epoch_zero p profile initial matrixA matrixB pre e w constraints complete
      (stageObject stage) index (by omega),transition,
    TmaTransfer.own_completion_unique e w constraints issue completion own⟩

#print axioms SourceCopyCompletion.history
end HopperMatmulParam
